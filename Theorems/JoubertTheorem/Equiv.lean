import Theorems.JoubertTheorem.A
import Theorems.JoubertTheorem.B

namespace TuriMath.JoubertTheorem

open Polynomial IntermediateField

universe u v

/-- `ringChar K ≠ 2` is the same as `(2 : K) ≠ 0`. -/
theorem ringChar_ne_two_iff (K : Type u) [Field K] : ringChar K ≠ 2 ↔ (2 : K) ≠ 0 := by
  constructor
  · intro h h2
    have hd : ringChar K ∣ 2 := (ringChar.spec K 2).mp (by exact_mod_cast h2)
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h1
    · have : (1 : K) = 0 := by
        have := (ringChar.spec K 1).mpr (by rw [h1])
        exact_mod_cast this
      exact one_ne_zero this
    · exact h h1
  · intro h h2
    apply h
    have := (ringChar.spec K 2).mpr (by rw [h2])
    exact_mod_cast this

/-- Equivalence of statements A and B. -/
theorem equiv : A.Statement.{u, v} ↔ B.Statement.{u, v} := by
  constructor
  · intro hA K L _ _ _ h6 hsep h2
    obtain ⟨x, hx, c₄, c₂, c₁, c₀, hmin⟩ := hA K L hsep h6 ((ringChar_ne_two_iff K).mpr h2)
    refine ⟨x, ?_, c₄, c₂, c₁, c₀, ?_⟩
    · intro y
      have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
      have htop := (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hint.isAlgebraic).mp hx
      have hy : y ∈ Algebra.adjoin K {x} := by rw [htop]; trivial
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
      exact hy
    · have h0 := minpoly.aeval K x
      rw [hmin] at h0
      simpa using h0
  · intro hB K L _ _ _ hsep h6 h2
    obtain ⟨μ, hgen, c₄, c₂, c₁, c₀, hroot⟩ := hB K L h6 hsep ((ringChar_ne_two_iff K).mp h2)
    have hmin := B.minpoly_eq h6 μ hgen c₄ c₂ c₁ c₀ hroot
    refine ⟨μ, ?_, c₄, c₂, c₁, c₀, hmin⟩
    have hint : IsIntegral K μ := Algebra.IsIntegral.isIntegral μ
    rw [IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hint.isAlgebraic, eq_top_iff]
    intro x _
    obtain ⟨q, rfl⟩ := hgen x
    exact Algebra.adjoin_singleton_eq_range_aeval K μ ▸ ⟨q, rfl⟩

end TuriMath.JoubertTheorem
