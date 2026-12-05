import Mathlib

/-!
# Joubert's theorem — statement B (Gauss, blind formalization)

Source (issue TuriMath/joubert-theorem#1, quoted exactly):

> if K and L are fields, L is a separable field extension of K of degree 6, and the
> characteristic of K is not equal to 2, then L is generated over K by some element λ in L,
> such that the minimal polynomial p of λ has the form
> p(t) = t⁶ + c₄t⁴ + c₂t² + c₁t + c₀, for some constants c₄, c₂, c₁, c₀ in K.

This version is deliberately elementary: no `minpoly`, no `IntermediateField`, no `ringChar`.

## Mapping, one line per part of the quote
* "K and L are fields"                      ↦ `K : Type u`, `L : Type v`, `[Field K] [Field L]`
* "L is a … field extension of K"           ↦ `[Algebra K L]`
* "of degree 6"                             ↦ `Module.finrank K L = 6` (dimension of L as a K-space)
* "separable"                               ↦ `Algebra.IsSeparable K L`
* "the characteristic of K is not equal to 2" ↦ `(2 : K) ≠ 0` (same as `ringChar K ≠ 2`)
* "L is generated over K by some element λ" ↦ `∃ μ : L, ∀ x : L, ∃ q : K[X], aeval μ q = x`
    (every element of L is a K-polynomial in μ; for algebraic μ this is K(μ) = L;
     `λ` is a Lean keyword, so the element is called `μ`)
* "minimal polynomial p of λ has the form t⁶ + c₄t⁴ + c₂t² + c₁t + c₀, cᵢ ∈ K"
                                            ↦ `∃ c₄ c₂ c₁ c₀ : K, μ⁶ + c₄μ⁴ + c₂μ² + c₁μ + c₀ = 0`
    Why this is the same: μ generates L, so its minimal polynomial has degree [L:K] = 6; a monic
    degree-6 polynomial killing μ is then divisible by, hence equal to, the minimal polynomial.
    This step is proved below as `minpoly_eq` (sanity section), so the elementary phrasing is
    checked by Lean, not just claimed.
-/

namespace TuriMath.JoubertTheorem.B

open Polynomial

universe u v

/-- Joubert's theorem, elementary phrasing. -/
def Statement : Prop :=
  ∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L],
    Module.finrank K L = 6 →
    Algebra.IsSeparable K L →
    (2 : K) ≠ 0 →
    ∃ μ : L,
      (∀ x : L, ∃ q : K[X], aeval μ q = x) ∧
      ∃ c₄ c₂ c₁ c₀ : K,
        μ ^ 6 + algebraMap K L c₄ * μ ^ 4 + algebraMap K L c₂ * μ ^ 2
          + algebraMap K L c₁ * μ + algebraMap K L c₀ = 0

/-! ## Sanity section -/

/-- The hypotheses can all hold at once: GF(3⁶) over GF(3) is separable of degree 6,
and 2 ≠ 0 in characteristic 3. -/
example : Module.finrank (ZMod 3) (GaloisField 3 6) = 6 ∧
    Algebra.IsSeparable (ZMod 3) (GaloisField 3 6) ∧ (2 : ZMod 3) ≠ 0 :=
  ⟨GaloisField.finrank 3 (by norm_num), inferInstance, by decide⟩

/-- Concrete check: the excluded case really is excluded, `2 = 0` in `ZMod 2`. -/
example : (2 : ZMod 2) = 0 := by decide

/-- Concrete check: in characteristic 5 the hypothesis holds, 2 ≠ 0 in `ZMod 5`. -/
example : (2 : ZMod 5) ≠ 0 := by decide

/-- Concrete check of the shape: in `ZMod 7`, μ = 3 satisfies t⁶ + 0t⁴ + 0t² + 0t − 1
(Fermat: 3⁶ = 729 = 104·7 + 1). -/
example : (3 : ZMod 7) ^ 6 + 0 * 3 ^ 4 + 0 * 3 ^ 2 + 0 * 3 + (-1) = 0 := by decide

/-- The elementary conclusion pins down the minimal polynomial: if μ generates L over K,
`[L:K] = 6`, and μ is a root of t⁶ + c₄t⁴ + c₂t² + c₁t + c₀, then that polynomial *is*
`minpoly K μ`. This is the bridge from the quote's "minimal polynomial has the form …"
to the phrasing used in `Statement`. -/
theorem minpoly_eq {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (h6 : Module.finrank K L = 6) (μ : L) (hgen : ∀ x : L, ∃ q : K[X], aeval μ q = x)
    (c₄ c₂ c₁ c₀ : K)
    (hroot : μ ^ 6 + algebraMap K L c₄ * μ ^ 4 + algebraMap K L c₂ * μ ^ 2
          + algebraMap K L c₁ * μ + algebraMap K L c₀ = 0) :
    minpoly K μ = X ^ 6 + C c₄ * X ^ 4 + C c₂ * X ^ 2 + C c₁ * X + C c₀ := by
  set p : K[X] := X ^ 6 + C c₄ * X ^ 4 + C c₂ * X ^ 2 + C c₁ * X + C c₀ with hp
  have hpdeg : p.natDegree = 6 := by rw [hp]; compute_degree!
  have hpmon : p.Monic := by rw [hp]; monicity!
  have hpμ : aeval μ p = 0 := by simp [hp, ← hroot]
  have hint : IsIntegral K μ := ⟨p, hpmon, by rwa [aeval_def] at hpμ⟩
  have htop : Algebra.adjoin K {μ} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨q, rfl⟩ := hgen x
    exact Algebra.adjoin_singleton_eq_range_aeval K μ ▸ ⟨q, rfl⟩
  have hdeg : (minpoly K μ).natDegree = 6 := by
    have h1 := IntermediateField.adjoin.finrank hint
    have h2 : IntermediateField.adjoin K {μ} = ⊤ := by
      exact (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hint.isAlgebraic).mpr htop
    rw [← h1, h2, IntermediateField.finrank_top', h6]
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hpmon
    (minpoly.dvd K μ hpμ) (by omega)).symm

end TuriMath.JoubertTheorem.B
