/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.Coprime.Basic

/-!
# Reciprocal polynomial kernels for isometries

Moving a power of an isometry across its bilinear form inverts that power. Reversing polynomial
coefficients changes evaluation at the inverse to evaluation at the original map, up to an
invertible power. Coprime polynomials then give orthogonal kernels by Bézout's identity.
-/

namespace LinearMap.BilinForm.ReciprocalKernel

open Polynomial Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private abbrev op (e : V ≃ₗ[K] V) : End K V := e.toLinearMap

private theorem cancel_pow (e : V ≃ₗ[K] V) (n j : ℕ) (hj : j ≤ n) :
    op e.symm ^ j * op e ^ n = op e ^ (n - j) := by
  have h (k : ℕ) : op e.symm ^ k * op e ^ k = 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ, mul_assoc, ← mul_assoc (op e.symm ^ k), ih, one_mul]
      exact LinearMap.ext e.symm_apply_apply
  conv_lhs => rw [← Nat.add_sub_of_le hj, pow_add]
  rw [← mul_assoc, h, one_mul]

private theorem reverse_eval (e : V ≃ₗ[K] V) (P : K[X]) :
    aeval (op e.symm) P * op e ^ P.natDegree = aeval (op e) P.reverse := by
  let n := P.natDegree
  rw [aeval_eq_sum_range, Finset.sum_mul, aeval_eq_sum_range' (n := n + 1)
    (lt_of_le_of_lt P.reverse_natDegree_le (Nat.lt_succ_self n))]
  change (∑ i ∈ Finset.range (n+1), (P.coeff i • op e.symm ^ i) * op e ^ n) = _
  rw [← Finset.sum_range_reflect (fun k => P.reverse.coeff k • op e ^ k) (n+1)]
  apply Finset.sum_congr rfl; intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [smul_mul_assoc, cancel_pow e n i hi', Nat.add_sub_cancel, coeff_reverse,
    revAt_le (show n - i ≤ P.natDegree from Nat.sub_le ..), Nat.sub_sub_self hi']

private theorem adj_eval {B : LinearMap.BilinForm K V} (u : B.IsometryEquiv B) (P : K[X])
    (x y : V) :
    B (aeval (op u.toLinearEquiv.symm) P x) y = B x (aeval (op u.toLinearEquiv) P y) := by
  let e := u.toLinearEquiv
  have move (x y : V) : B (e.symm x) y = B x (e y) := by
    have h := u.map_app' (e.symm x) y
    change B (e (e.symm x)) (e y) = _ at h
    rw [e.apply_symm_apply] at h; exact h.symm
  have powers (k : ℕ) (x y : V) : B ((op e.symm ^ k) x) y = B x ((op e ^ k) y) := by
    induction k generalizing x y with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ' (op e.symm), pow_succ (op e)]
      exact (move _ _).trans (ih _ _)
  rw [aeval_eq_sum_range, aeval_eq_sum_range]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl; intro i _; rw [powers]

private theorem same_range (e : V ≃ₗ[K] V) (P : K[X]) (hp : P.coeff 0 ≠ 0) :
    LinearMap.range (aeval (op e) (C (P.coeff 0)⁻¹ * P.reverse)) =
      LinearMap.range (aeval (op e.symm) P) := by
  have hsur (k : ℕ) : Function.Surjective (op e ^ k) := by
    induction k with
    | zero => exact Function.surjective_id
    | succ k ih => rw [pow_succ]; exact ih.comp e.surjective
  rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    LinearMap.range_smul _ _ (inv_ne_zero hp), ← reverse_eval]
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (hsur _))

private theorem bezout_range (a : End K V) {R Q : K[X]} (h : IsCoprime R Q) :
    LinearMap.ker (aeval a Q) ≤ LinearMap.range (aeval a R) := by
  obtain ⟨f, g, he⟩ := h
  have h' := congrArg (aeval a) he
  rw [mul_comm f R, map_add, map_mul, map_mul, map_one] at h'
  intro x hx
  refine ⟨aeval a f x, ?_⟩
  have k := LinearMap.congr_fun h' x
  change aeval a R (aeval a f x) + aeval a g (aeval a Q x) = x at k
  simpa only [LinearMap.mem_ker.mp hx, map_zero, add_zero] using k

end LinearMap.BilinForm.ReciprocalKernel

namespace LinearMap.BilinForm

open Polynomial ReciprocalKernel

/-- **Kernel as the perpendicular of a reciprocal image.** Let $B$ be a nondegenerate bilinear
form over a field and let $u$ be a linear automorphism preserving $B$. For $P(0)\ne0$, set
$P^\#=P(0)^{-1}X^{\deg P}P(X^{-1})$. Then $\ker P(u)=(\operatorname{im} P^\#(u))^\perp$,
where the right perpendicular consists of $x$ such that $B(y,x)=0$ for every $y$ in the image.

Source: C. de Seguins Pazzis, *When does a linear map belong to at least one orthogonal or
symplectic group?*, Linear Algebra and its Applications 436 (2012), no. 5, 1385–1405,
[DOI](https://doi.org/10.1016/j.laa.2011.08.035), read under the earlier title *The union of all
orthogonal or symplectic groups* in [arXiv:1008.4458v2](https://arxiv.org/pdf/1008.4458v2#page=10),
Proposition 8, p. 10, with the reciprocal from Definition 2, p. 4. The proposition assumes finite
dimension, a symmetric or alternating form, and monic $P$. The right-perpendicular statement
without these three assumptions is proved here. -/
public theorem ker_aeval_eq_orthogonal_range_reciprocal {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) (u : B.IsometryEquiv B)
    (P : K[X]) (hp : P.coeff 0 ≠ 0) :
    LinearMap.ker (aeval u.toLinearEquiv.toLinearMap P) = B.orthogonal
      (LinearMap.range (aeval u.toLinearEquiv.toLinearMap (C (P.coeff 0)⁻¹ * P.reverse))) := by
  rw [same_range u.toLinearEquiv P hp]
  ext x; constructor
  · intro hx y hy; obtain ⟨v, rfl⟩ := hy
    rw [adj_eval u P v x, LinearMap.mem_ker.mp hx, map_zero]
  · intro hx; apply hB.2; intro y
    rw [← adj_eval u P y x]; exact hx _ ⟨y, rfl⟩

/-- **Orthogonality of polynomial kernels for an isometry.** Let $B$ be a nondegenerate bilinear
form over a field and let $u$ be a linear automorphism preserving $B$. For $P(0)\ne0$, set
$P^\#=P(0)^{-1}X^{\deg P}P(X^{-1})$.
If $P^\#$ is coprime to $Q$, then $B(y,x)=0$ for every $x\in\ker P(u)$ and $y\in\ker Q(u)$.
For symmetric or alternating forms the kernels are orthogonal in either order.

Source: C. de Seguins Pazzis, *When does a linear map belong to at least one orthogonal or
symplectic group?*, Linear Algebra and its Applications 436 (2012), no. 5, 1385–1405,
[DOI](https://doi.org/10.1016/j.laa.2011.08.035), read under the earlier title *The union of all
orthogonal or symplectic groups* in [arXiv:1008.4458v2](https://arxiv.org/pdf/1008.4458v2#page=10),
Corollary 9, p. 10. The source treats monic polynomials with nonzero constant terms and a regular
symmetric or alternating form in finite dimension. The right-perpendicular inclusion for general
nondegenerate bilinear forms, without finite dimension or monicity and with no restriction on
$Q(0)$, is proved here. -/
public theorem ker_aeval_le_orthogonal_ker_of_coprime_reciprocal {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (u : B.IsometryEquiv B) (P Q : K[X]) (hp : P.coeff 0 ≠ 0)
    (hc : IsCoprime (C (P.coeff 0)⁻¹ * P.reverse) Q) :
    LinearMap.ker (aeval u.toLinearEquiv.toLinearMap P) ≤
      B.orthogonal (LinearMap.ker (aeval u.toLinearEquiv.toLinearMap Q)) :=
  (B.ker_aeval_eq_orthogonal_range_reciprocal hB u P hp).le.trans
    (B.orthogonal_le (bezout_range _ hc))

end LinearMap.BilinForm
