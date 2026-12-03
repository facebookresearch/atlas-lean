/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ring

/-!
# Minimizing a positive definite quadratic form on a hyperplane

For a real positive definite matrix `A` on a finite index type, a nonzero normal `a`, and any
level `b : ℝ`, the quadratic form of `A` on `aᵀ x = b` has a unique minimizer. With
`d = aᵀ A⁻¹ a > 0`, that minimizer is `(b / d) • (A⁻¹ a)`, with value `b² / d`.

## References

* Robert C. Merton, *An Analytic Derivation of the Efficient Portfolio Frontier*,
  The Journal of Financial and Quantitative Analysis 7(4) (1972), 1851–1872,
  § II, p. 1855, discussion following equation (13). The portfolio formula there uses
  `a = 1` and `b = 1`; here we allow an arbitrary nonzero normal and arbitrary level.
  <https://www.jstor.org/stable/2329621>
-/

public section

namespace Matrix

open MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence (quadForm)

/-- **Minimum of a positive definite quadratic form on a hyperplane.** Let `A` be a real positive
 definite matrix on a finite index type with decidable equality, `a` a nonzero vector, and `b`
 any real number (including zero). Then `d = aᵀ A⁻¹ a` is positive and
 `x₀ = (b / d) • (A⁻¹ a)` satisfies `aᵀ x₀ = b`. Its quadratic form value is `b² / d` and is
 at most that of every `x` with `aᵀ x = b`, with equality exactly when `x = x₀`. The inverse of
 `A` exists by positive definiteness and the formula never divides by zero.

 The case of the all-ones normal and level one gives the weights and minimum variance in
 Robert C. Merton, *An Analytic Derivation of the Efficient Portfolio Frontier*, § II, p. 1855,
 following equation (13). -/
theorem PosDef.quadForm_min_on_dotProduct_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {a : ι → ℝ} (ha : a ≠ 0) (b : ℝ) :
    let d := a ⬝ᵥ (A⁻¹ *ᵥ a)
    let x₀ := (b / d) • (A⁻¹ *ᵥ a)
    0 < d ∧ a ⬝ᵥ x₀ = b ∧ quadForm A x₀ = b ^ 2 / d ∧
      ∀ x : ι → ℝ, a ⬝ᵥ x = b →
        quadForm A x₀ ≤ quadForm A x ∧ (quadForm A x = quadForm A x₀ ↔ x = x₀) := by
  dsimp only
  set d : ℝ := a ⬝ᵥ (A⁻¹ *ᵥ a) with hd
  set x₀ : ι → ℝ := (b / d) • (A⁻¹ *ᵥ a) with hx₀
  have hdpos : 0 < d := by simpa only [hd, star_trivial] using hA.inv.dotProduct_mulVec_pos ha
  have hfeasible : a ⬝ᵥ x₀ = b := by
    rw [hx₀, dotProduct_smul, smul_eq_mul, ← hd, div_mul_cancel₀ _ hdpos.ne']
  have hmulVec : A *ᵥ x₀ = (b / d) • a := by
    rw [hx₀, mulVec_smul, mulVec_mulVec,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA.isUnit), one_mulVec]
  have hvalue : quadForm A x₀ = b ^ 2 / d := by
    rw [quadForm, hmulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm x₀ a, hfeasible]
    ring
  refine ⟨hdpos, hfeasible, hvalue, ?_⟩
  intro x hx
  by_cases heq : x = x₀
  · simp [heq]
  have hcross : (x - x₀) ⬝ᵥ (A *ᵥ x₀) = 0 := by
    rw [hmulVec, dotProduct_smul, dotProduct_comm (x - x₀) a, dotProduct_sub,
      hx, hfeasible, sub_self, smul_zero]
  have hsymm : A.IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian
  have hcross' : x₀ ⬝ᵥ (A *ᵥ (x - x₀)) = 0 := by
    rw [hsymm.dotProduct_mulVec_comm, hcross]
  have hexpand : quadForm A x = quadForm A x₀ + quadForm A (x - x₀) := calc
    quadForm A x = quadForm A ((x - x₀) + x₀) := by rw [sub_add_cancel]
    _ = _ := by
      simp only [quadForm, mulVec_add, add_dotProduct, dotProduct_add,
        hcross, hcross', zero_add, add_comm]
  have hpos : 0 < quadForm A (x - x₀) := by
    simpa only [quadForm, star_trivial] using hA.dotProduct_mulVec_pos (sub_ne_zero.mpr heq)
  have hlt : quadForm A x₀ < quadForm A x := by
    rw [hexpand]
    exact lt_add_of_pos_right _ hpos
  exact ⟨hlt.le, iff_of_false (ne_of_gt hlt) heq⟩

end Matrix
