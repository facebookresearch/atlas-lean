/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.UnitaryGroup
import MathlibExt.LinearAlgebra.Matrix.Factorizations.Polar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unitary alignment of positive square roots

The squared Frobenius distance expands into the two traces minus a real trace pairing. Apply
the unitary polar decomposition to the product of the square roots. The polar factor maximizes
that pairing: the difference is controlled by a squared Frobenius norm weighted by the positive
polar part. The argument never inverts either input and applies to singular matrices.
-/

@[expose] public section

open Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

namespace Matrix
namespace BuresWasserstein

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev M (ι : Type*) := Matrix ι ι ℂ

private lemma frobenius_sq (T : M ι) : ‖T‖ ^ 2 = (Tᴴ * T).trace.re := by
  have h : (Tᴴ * T).trace = ((∑ i, ∑ j, Complex.normSq (T j i) : ℝ) : ℂ) := by
    simp [trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
      Complex.normSq_eq_conj_mul_self]
  rw [h, Complex.ofReal_re, sum_comm, frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Complex.sq_norm]
  exact Real.sq_sqrt (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ Complex.normSq_nonneg (T i j))

private lemma distance_expansion (T S : M ι) :
    ‖T - S‖ ^ 2 = (Tᴴ * T).trace.re + (Sᴴ * S).trace.re - 2 * (Sᴴ * T).trace.re := by
  have he : (Tᴴ * S).trace.re = (Sᴴ * T).trace.re := by
    rw [← show (Sᴴ * T)ᴴ = Tᴴ * S by simp, trace_conjTranspose]; rfl
  rw [frobenius_sq, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [trace_sub, Complex.sub_re, he]; ring

private lemma star_mul_self_unitary (U : unitaryGroup ι ℂ) : U.valᴴ * U.val = 1 :=
  mem_unitaryGroup_iff'.mp U.2

private lemma left_inner (Q : M ι) (U : unitaryGroup ι ℂ) :
    (U.val * Q)ᴴ * (U.val * Q) = Qᴴ * Q := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ, star_mul_self_unitary,
    one_mul]

-- The nonnegative quantity is the squared distance between the two unitaries applied
-- to the square root of the polar part. Thus no inverse of that part is needed.
private lemma weighted_trace_bound (P : M ι) (hp : P.PosSemidef) (U V : unitaryGroup ι ℂ) :
    (U.valᴴ * (V.val * P)).trace.re ≤ P.trace.re := by
  let Q := CFC.sqrt P
  have hQ : Qᴴ = Q := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq
  have hQ2 : Q * Q = P := CFC.sqrt_mul_sqrt_self P hp.nonneg
  have h := sq_nonneg ‖V.val * Q - U.val * Q‖
  rw [distance_expansion, left_inner, left_inner, hQ, hQ2] at h
  have hcross : ((U.val * Q)ᴴ * (V.val * Q)).trace = (U.valᴴ * (V.val * P)).trace := by
    rw [conjTranspose_mul, hQ]
    calc ((Q * U.valᴴ) * (V.val * Q)).trace = (Q * ((U.valᴴ * V.val) * Q)).trace := by
           simp only [Matrix.mul_assoc]
         _ = ((U.valᴴ * V.val * Q) * Q).trace := trace_mul_comm ..
         _ = _ := by simp only [Matrix.mul_assoc, hQ2]
  rw [hcross] at h; linarith

private lemma loss (R S : M ι) (hr : Rᴴ = R) (hs : Sᴴ = S) (U : unitaryGroup ι ℂ) :
    ‖R - S * U.val‖ ^ 2 =
      (R * R).trace.re + (S * S).trace.re - 2 * (U.valᴴ * (S * R)).trace.re := by
  rw [distance_expansion, hr, conjTranspose_mul, hs]
  simp only [Matrix.mul_assoc]
  have h1 : (U.valᴴ * (S * (S * U.val))).trace = (S * S).trace := by
    rw [← Matrix.mul_assoc S S, ← Matrix.mul_assoc, trace_mul_cycle,
      show U.val * U.valᴴ = 1 from mem_unitaryGroup_iff.mp U.2, one_mul]
  rw [h1]

end BuresWasserstein

open BuresWasserstein in
/-- **Bures–Wasserstein distance as a unitary Frobenius minimum.**
For complex Hermitian positive semidefinite $A,B$, the minimum of $\|A^{1/2}-B^{1/2}U\|_F^2$
over all unitaries $U$ is the sum of the traces of $A$ and $B$ minus twice
$\operatorname{tr}\sqrt{A^{1/2}BA^{1/2}}$. A unitary polar factor of $B^{1/2}A^{1/2}$ attains it.
The norm is Frobenius, not operator; the real parts give the real trace values.
Singular inputs are allowed and no uniqueness of the polar factor or minimizer is asserted.

Source: R. Bhatia, T. Jain and Y. Lim, *On the Bures–Wasserstein distance between positive
definite matrices*, Expositiones Mathematicae 37 (2019), 165–191
(https://doi.org/10.1016/j.exmath.2018.01.002), read in arXiv:1712.01504v1, Theorem 1,
(3)–(4), pp. 2–3 (https://arxiv.org/pdf/1712.01504v1#page=2). The squared form and polar
attainment are explicit in the proof. -/
theorem PosSemidef.bures_wasserstein_unitary_minimum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    let R := CFC.sqrt A
    let S := CFC.sqrt B
    let H := CFC.sqrt (R * B * R)
    let t := A.trace.re + B.trace.re - 2 * H.trace.re
    IsLeast {v : ℝ | ∃ U : unitaryGroup ι ℂ, ‖R - S * U.val‖ ^ 2 = v} t ∧
      ∃ U : unitaryGroup ι ℂ, S * R = U.val * H ∧ ‖R - S * U.val‖ ^ 2 = t := by
  let R := CFC.sqrt A
  let S := CFC.sqrt B
  let H := CFC.sqrt (R * B * R)
  let t := A.trace.re + B.trace.re - 2 * H.trace.re
  have hR : Rᴴ = R := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hS : Sᴴ = S := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hR2 : R * R = A := CFC.sqrt_mul_sqrt_self A ha.nonneg
  have hS2 : S * S = B := CFC.sqrt_mul_sqrt_self B hb.nonneg
  obtain ⟨V, P, hp, hp2, hpol⟩ := (S * R).exists_unitaryGroup_posSemidef
  have he : H = P := by
    apply CFC.sqrt_unique _ hp.nonneg
    rw [hp2, conjTranspose_mul, hR, hS]
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc S S, hS2]
  have hcost (U : unitaryGroup ι ℂ) := loss R S hR hS U
  simp only [hR2, hS2, hpol] at hcost
  have hatt : ‖R - S * V.val‖ ^ 2 = t := by
    rw [hcost, ← Matrix.mul_assoc, star_mul_self_unitary, one_mul]; simp only [t, he]
  have hfac : S * R = V.val * H := by rw [he, hpol]
  refine ⟨⟨⟨V, hatt⟩, ?_⟩, V, hfac, hatt⟩
  rintro v ⟨U, rfl⟩
  change t ≤ ‖R - S * U.val‖ ^ 2
  rw [hcost]; dsimp only [t]; rw [he]
  linarith [weighted_trace_bound P hp U V]

end Matrix
