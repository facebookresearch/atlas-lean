/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Magnitudes and zeros of finite-field Jacobi sums

## References

* K. Conrad, *Gauss and Jacobi sums on finite fields and Z/mZ*, §2.
-/

namespace FiniteField
variable {F : Type*} [Field F] [Fintype F]

private lemma jnorm {χ φ : MulChar F ℂ} (hχ : χ ≠ 1) (hφ : φ ≠ 1) (hprod : χ * φ ≠ 1) :
    ‖jacobiSum χ φ‖ = Real.sqrt (Fintype.card F) := by
  have hchar : ringChar ℂ ≠ ringChar F := by
    rw [ringChar.eq_zero]; exact (CharP.char_is_prime F (ringChar F)).ne_zero.symm
  have H := jacobiSum_mul_jacobiSum_inv hchar hχ hφ hprod
  have hconj : (starRingEnd ℂ) (jacobiSum χ φ) = jacobiSum χ⁻¹ φ⁻¹ := by
    simp only [jacobiSum, map_sum, map_mul, starRingEnd_apply, MulChar.star_apply']
  rw [← hconj, Complex.mul_conj] at H
  have hr : Complex.normSq (jacobiSum χ φ) = Fintype.card F := by exact_mod_cast H
  rw [← hr, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

open scoped Classical in
/-- **Magnitude of a Jacobi sum.** Over a finite field of size $q$, extend both complex-valued
multiplicative characters to zero by zero. If both are trivial, the magnitude is $q-2$. If at
least one is nontrivial but either one character or their product is trivial, the magnitude is
one. In all other cases it is $\sqrt q$.

Source: K. Conrad, [*Gauss and Jacobi sums on finite fields and Z/mZ*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf), §2, Corollary 2.5 and Theorem 2.6, pp. 3–4. -/
public theorem norm_jacobiSum_cases (χ φ : MulChar F ℂ) :
    ‖jacobiSum χ φ‖ = if χ = 1 ∧ φ = 1 then (Fintype.card F : ℝ) - 2
      else if χ = 1 ∨ φ = 1 ∨ χ * φ = 1 then 1 else Real.sqrt (Fintype.card F) := by
  classical
  by_cases hχ : χ = 1
  · subst χ
    by_cases hφ : φ = 1
    · subst φ
      have hq : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast (Fintype.one_lt_card (α := F))
      simp only [true_and, ite_true, jacobiSum_one_one]
      rw [show (Fintype.card F : ℂ)-2 = (((Fintype.card F : ℝ)-2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hq)]
    · simp [hφ, jacobiSum_one_nontrivial hφ]
  · by_cases hφ : φ = 1
    · subst φ; rw [jacobiSum_comm]; simp [hχ, jacobiSum_one_nontrivial hχ]
    · by_cases hp : χ*φ=1
      · have he : φ = χ⁻¹ := eq_inv_of_mul_eq_one_right hp
        have hn : ‖χ (-1)‖ = 1 := by
          exact Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity (-1 : Fˣ))
        simp [hχ, he, jacobiSum_nontrivial_inv hχ, hn]
      · simp [hχ, hφ, hp, jnorm hχ hφ hp]

/-- **Zero locus of Jacobi sums.** Let both complex multiplicative characters of a finite field
be extended by zero at zero, including the trivial character. Their Jacobi sum vanishes exactly
when the field has two elements and both characters are trivial.

Source: K. Conrad, [*Gauss and Jacobi sums on finite fields and Z/mZ*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf), §2, observation following Theorem 2.6, p. 4. -/
public theorem jacobiSum_eq_zero_iff (χ φ : MulChar F ℂ) :
    jacobiSum χ φ = 0 ↔ Fintype.card F = 2 ∧ χ = 1 ∧ φ = 1 := by
  classical
  rw [← norm_eq_zero, norm_jacobiSum_cases]
  have hs : Real.sqrt (Fintype.card F : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  split_ifs with h hp
  · simp [h.1, h.2, sub_eq_zero]; norm_cast
  · simp [h]
  · simp [h, hs]

end FiniteField
