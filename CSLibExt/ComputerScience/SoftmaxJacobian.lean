/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Attention.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import MathlibExt.Analysis.Calculus.Jacobian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Softmax Jacobian

This module proves that on `Fin n → ℝ` with `2 ≤ n`, the Jacobian matrix of
`Cslib.MachineLearning.softmax` at every `z` is symmetric positive semidefinite and
given by `diag(p) - p pᵀ` with `p = softmax z`.

## Main results

* `Cslib.MachineLearning.softmax_jacobian`: the Jacobian equation together with
  `IsSymm` and `PosSemidef` of the right-hand side. Each entry is computed by the
  quotient rule along the coordinate line `t ↦ z + t • eⱼ`, where the numerator
  contributes `exp (z i)` when `i = j` and the denominator contributes
  `exp (z j)`. Symmetry follows from symmetry of the diagonal part and of the
  rank-one part `p pᵀ`. Positive semidefiniteness is the variance identity
  `xᵀMx = ∑ i, p i * (x i - μ) ^ 2` with `μ = p ⬝ᵥ x`, using that the weights are
  nonnegative and sum to one; the hypothesis `2 ≤ n` provides `Nonempty (Fin n)`
  for the sum facts.

## References

Source: H. Kim, G. Papamakarios and A. Mnih, *The Lipschitz constant of self-attention*,
Proceedings of the 38th International Conference on Machine Learning (ICML 2021),
PMLR 139, 5562–5571, Appendix A (softmax Jacobian) and proof of Theorem 3.1,
https://proceedings.mlr.press/v139/kim21i.html.
-/

public section

namespace Cslib.MachineLearning

open scoped Matrix

/-- **Softmax Jacobian.** On `Fin n → ℝ` with `2 ≤ n`, the Jacobian matrix of
`Cslib.MachineLearning.softmax` at every `z` is symmetric positive semidefinite and
given by `diag(p) - p p^T` with `p = softmax z`: the Lean statement is
`MetaMathlibExt.jacobianMatrix softmax z = Matrix.diagonal p - Matrix.vecMulVec p p`
together with `IsSymm` and `PosSemidef` of the right-hand side.

Source: H. Kim, G. Papamakarios and A. Mnih, *The Lipschitz constant of self-attention*,
Proceedings of the 38th International Conference on Machine Learning (ICML 2021),
PMLR 139, 5562–5571, Appendix A (softmax Jacobian) and proof of Theorem 3.1,
https://proceedings.mlr.press/v139/kim21i.html. -/
public theorem softmax_jacobian {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℝ) :
    MetaMathlibExt.jacobianMatrix (Cslib.MachineLearning.softmax (ι := Fin n)) z
      = Matrix.diagonal (Cslib.MachineLearning.softmax z)
        - Matrix.vecMulVec (Cslib.MachineLearning.softmax z)
          (Cslib.MachineLearning.softmax z)
    ∧ (Matrix.diagonal (Cslib.MachineLearning.softmax z)
        - Matrix.vecMulVec (Cslib.MachineLearning.softmax z)
          (Cslib.MachineLearning.softmax z)).IsSymm
    ∧ (Matrix.diagonal (Cslib.MachineLearning.softmax z)
        - Matrix.vecMulVec (Cslib.MachineLearning.softmax z)
          (Cslib.MachineLearning.softmax z)).PosSemidef := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set p : Fin n → ℝ := Cslib.MachineLearning.softmax z
  set S : ℝ := ∑ k, Real.exp (z k) with hSdef
  have hSpos : 0 < S := @Real.sum_exp_pos (Fin n) _ hne z
  have hSne : S ≠ 0 := ne_of_gt hSpos
  have hsum : ∑ i, p i = 1 := @sum_softmax (Fin n) _ hne z
  have hnonneg : ∀ i, 0 ≤ p i := fun i => softmax_nonneg z i
  have hp_eq : ∀ i, p i = Real.exp (z i) / S := fun i => rfl
  have hentry : ∀ i j : Fin n,
      MetaMathlibExt.jacobianMatrix (Cslib.MachineLearning.softmax (ι := Fin n)) z i j
        = (Matrix.diagonal p - Matrix.vecMulVec p p) i j := by
    intro i j
    rw [MetaMathlibExt.jacobianMatrix_apply]
    set e : Fin n → ℝ := Pi.single j (1 : ℝ) with he
    have hφ : ∀ k : Fin n, HasDerivAt (fun t : ℝ => (z + t • e) k) (e k) 0 := by
      intro k
      have h1 : HasDerivAt (fun t : ℝ => z k + e k * t) (e k * 1) 0 :=
        HasDerivAt.const_add (z k) ((hasDerivAt_id' (0 : ℝ)).const_mul (e k))
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm (e k), one_mul] using h1
    have hN : HasDerivAt (fun t : ℝ => Real.exp ((z + t • e) i)) (Real.exp (z i) * e i) 0 := by
      simpa only [zero_smul, add_zero] using (hφ i).exp
    have hSd : HasDerivAt (fun t : ℝ => ∑ k, Real.exp ((z + t • e) k)) (Real.exp (z j)) 0 := by
      have hterm : ∀ k : Fin n, HasDerivAt (fun t : ℝ => Real.exp ((z + t • e) k))
          (Real.exp (z k) * e k) 0 := by
        intro k
        simpa only [zero_smul, add_zero] using (hφ k).exp
      have hderiv : (∑ k ∈ Finset.univ, Real.exp (z k) * e k) = Real.exp (z j) := by
        simp only [he, Pi.single_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq']
        simp
      have hsumd : HasDerivAt (fun t : ℝ => ∑ k, Real.exp ((z + t • e) k))
          (∑ k ∈ Finset.univ, Real.exp (z k) * e k) 0 :=
        HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hterm k)
      rw [hderiv] at hsumd
      exact hsumd
    have hSD : ∑ k, Real.exp ((z + (0 : ℝ) • e) k) = S := by
      simp only [hSdef, zero_smul, add_zero]
    have hN0 : Real.exp ((z + (0 : ℝ) • e) i) = Real.exp (z i) := by
      simp only [zero_smul, add_zero]
    have hD0 : ∑ k, Real.exp ((z + (0 : ℝ) • e) k) ≠ 0 := by
      rw [hSD]
      exact hSne
    have hquot := hN.div hSd hD0
    have hfun : (fun t : ℝ => Cslib.MachineLearning.softmax (z + t • e) i)
        = (fun t : ℝ => Real.exp ((z + t • e) i)) /
          (fun t : ℝ => ∑ k, Real.exp ((z + t • e) k)) := by
      funext t
      rfl
    rw [hfun]
    have hqv : deriv ((fun t : ℝ => Real.exp ((z + t • e) i)) /
        (fun t : ℝ => ∑ k, Real.exp ((z + t • e) k))) 0
        = (Real.exp (z i) * e i * S - Real.exp (z i) * Real.exp (z j)) / S ^ 2 := by
      rw [← hSD]
      nth_rewrite 2 [← hN0]
      exact hquot.deriv
    rw [hqv]
    rw [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, he, Pi.single_apply]
    by_cases hij : i = j
    · simp only [ite_eq_left hij]
      rw [hp_eq i, hp_eq j]
      field_simp
    · simp only [ite_eq_right hij]
      rw [hp_eq i, hp_eq j]
      field_simp
      ring
  have hSymm : (Matrix.diagonal p - Matrix.vecMulVec p p).IsSymm := by
    have hvv : (Matrix.vecMulVec p p)ᵀ = Matrix.vecMulVec p p := by
      rw [Matrix.transpose_vecMulVec]
    exact Matrix.IsSymm.sub (Matrix.isSymm_diagonal p) hvv
  have hPSD : (Matrix.diagonal p - Matrix.vecMulVec p p).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hSymm) ?_
    intro x
    rw [star_trivial]
    have hmul : ∀ a, ((Matrix.diagonal p - Matrix.vecMulVec p p) *ᵥ x) a
        = p a * x a - p a * (p ⬝ᵥ x) := by
      intro a
      have h1 : ((Matrix.diagonal p - Matrix.vecMulVec p p) *ᵥ x) a
          = ∑ b, ((Matrix.diagonal p - Matrix.vecMulVec p p) a b * x b) := rfl
      rw [h1]
      simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, sub_mul,
        Finset.sum_sub_distrib]
      have hdiag : (∑ b, (if a = b then p a else 0) * x b) = p a * x a := by
        have heq : ∀ b, (if a = b then p a else 0) * x b
            = (if a = b then p a * x b else 0) := by
          intro b
          by_cases hab : a = b <;> simp [hab]
        rw [Finset.sum_congr rfl (fun b _ => heq b), Finset.sum_ite_eq]
        simp
      have hrank : (∑ b, p a * p b * x b) = p a * (p ⬝ᵥ x) := by
        have hμ : p ⬝ᵥ x = ∑ b, p b * x b := rfl
        rw [hμ, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      rw [hdiag, hrank]
    have hdot : x ⬝ᵥ ((Matrix.diagonal p - Matrix.vecMulVec p p) *ᵥ x)
        = ∑ a, x a * (p a * x a - p a * (p ⬝ᵥ x)) := by
      have hrfl : x ⬝ᵥ ((Matrix.diagonal p - Matrix.vecMulVec p p) *ᵥ x)
          = ∑ a, x a * (((Matrix.diagonal p - Matrix.vecMulVec p p) *ᵥ x) a) := rfl
      rw [hrfl]
      apply Finset.sum_congr rfl
      intro a _
      rw [hmul a]
    have hL : (∑ a, x a * (p a * x a - p a * (p ⬝ᵥ x)))
        = (∑ a, p a * x a ^ 2) - (p ⬝ᵥ x) ^ 2 := by
      have e1 : ∀ a, x a * (p a * x a - p a * (p ⬝ᵥ x))
          = p a * x a ^ 2 - (p ⬝ᵥ x) * (p a * x a) := by
        intro a
        ring
      rw [Finset.sum_congr rfl (fun a _ => e1 a), Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      have hμ : p ⬝ᵥ x = ∑ a, p a * x a := rfl
      rw [← hμ]
      ring
    have hR : (∑ a, p a * (x a - p ⬝ᵥ x) ^ 2)
        = (∑ a, p a * x a ^ 2) - (p ⬝ᵥ x) ^ 2 := by
      have e2 : ∀ a, p a * (x a - p ⬝ᵥ x) ^ 2
          = p a * x a ^ 2 - 2 * (p ⬝ᵥ x) * (p a * x a) + (p ⬝ᵥ x) ^ 2 * p a := by
        intro a
        ring
      rw [Finset.sum_congr rfl (fun a _ => e2 a), Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hμ : p ⬝ᵥ x = ∑ a, p a * x a := rfl
      rw [← hμ, hsum]
      ring
    have hkey : x ⬝ᵥ ((Matrix.diagonal p - Matrix.vecMulVec p p) *ᵥ x)
        = ∑ a, p a * (x a - p ⬝ᵥ x) ^ 2 := by
      rw [hdot, hL, hR]
    rw [hkey]
    apply Finset.sum_nonneg
    intro a _
    apply mul_nonneg (hnonneg a)
    exact sq_nonneg (x a - p ⬝ᵥ x)
  refine ⟨?_, hSymm, hPSD⟩
  ext a b
  exact hentry a b

end Cslib.MachineLearning
