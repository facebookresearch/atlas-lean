/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
import MathlibExt.LinearAlgebra.Matrix.Factorizations.Polar

/-!
# A trace-norm bound using the overlap of positive square roots

The estimate uses the trace of the product of the two positive square roots, not the trace
norm of their product. No commutativity, invertibility or trace normalization is needed.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace Matrix
namespace TraceAffinity

private abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

-- With identity weight the matrix inner product is the Hilbert–Schmidt pairing. Its norm
-- here is local to this proof; in particular, it is not the matrix operator norm.
private lemma trace_cs {n : ℕ} (X Y : Sq n) : (X * Yᴴ).trace.re ≤
    Real.sqrt (X * Xᴴ).trace.re * Real.sqrt (Y * Yᴴ).trace.re := by
  let := (1 : Sq n).toMatrixSeminormedAddCommGroup (Fin n) PosSemidef.one
  let := (1 : Sq n).toMatrixInnerProductSpace (Fin n) PosSemidef.one
  have hh := re_inner_le_norm (𝕜 := ℂ) Y X
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) Y, norm_eq_sqrt_re_inner (𝕜 := ℂ) X] at hh
  change (X * 1 * Yᴴ).trace.re ≤ Real.sqrt (Y * 1 * Yᴴ).trace.re *
    Real.sqrt (X * 1 * Xᴴ).trace.re at hh
  simpa only [Matrix.mul_one, mul_comm (Real.sqrt (Y * Yᴴ).trace.re)] using hh

private lemma polar_abs {n : ℕ} (T : Sq n) : ∃ U : Sq n, U * Uᴴ = 1 ∧ Uᴴ * T = CFC.abs T := by
  obtain ⟨Q, P, hp, hPP, hT⟩ := exists_unitaryGroup_posSemidef T
  have hq : Q.valᴴ * Q.val = 1 := mem_unitaryGroup_iff'.mp Q.2
  refine ⟨Q.val, mem_unitaryGroup_iff.mp Q.2, ?_⟩
  have hP : CFC.abs T = P := CFC.sqrt_unique hPP hp.nonneg
  rw [hP, hT, ← Matrix.mul_assoc, hq, one_mul]

private lemma pairing {n : ℕ} (U S D : Sq n) (hu : U * Uᴴ = 1) :
    (Uᴴ * (S * Dᴴ)).trace.re ≤ Real.sqrt (S * Sᴴ).trace.re * Real.sqrt (D * Dᴴ).trace.re := by
  have h := trace_cs (Uᴴ * S) D
  have he : ((Uᴴ * S) * (Uᴴ * S)ᴴ).trace = (S * Sᴴ).trace := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose,
      show (Uᴴ * S) * (Sᴴ * U) = Uᴴ * (S * Sᴴ) * U by simp only [Matrix.mul_assoc],
      trace_mul_cycle, hu, one_mul]
  rw [he, Matrix.mul_assoc] at h
  exact h

end TraceAffinity

open TraceAffinity in
/-- **Trace-norm upper bound from quantum affinity.**
For complex positive semidefinite matrices $A,B$ of the same size, the trace norm of $A-B$
and the overlap of their positive square roots satisfy
$\|A-B\|_1^2+4(\operatorname{tr}(\sqrt A\sqrt B))^2\le(\operatorname{tr}(A+B))^2$.
Here $\|A-B\|_1=\operatorname{tr}|A-B|$, with $|X|=\sqrt{X^*X}$, and the traces are real.
Neither matrix needs to have unit trace.

Source: K. M. R. Audenaert et al., *The Quantum Chernoff Bound*, arXiv:quant-ph/0610027v1,
Appendix B, Theorem 2, (16), p. 5 (https://arxiv.org/pdf/quant-ph/0610027v1#page=5). -/
theorem PosSemidef.trace_norm_sq_add_four_affinity_sq_le {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (CFC.abs (A - B)).trace.re ^ 2 + 4 * (CFC.sqrt A * CFC.sqrt B).trace.re ^ 2 ≤
      (A + B).trace.re ^ 2 := by
  let P := CFC.sqrt A
  let Q := CFC.sqrt B
  have ph : Pᴴ = P := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have qh : Qᴴ = Q := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have pp : P * P = A := CFC.sqrt_mul_sqrt_self A ha.nonneg
  have qq : Q * Q = B := CFC.sqrt_mul_sqrt_self B hb.nonneg
  let S := P + Q
  let D := P - Q
  obtain ⟨U, hu, habs⟩ := polar_abs (A - B)
  have sum : S * Dᴴ + D * Sᴴ = (A - B) + (A - B) := by
    simp only [S, D, conjTranspose_sub, conjTranspose_add, ph, qh, Matrix.add_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_add, pp, qq]
    abel
  have hp := pairing U S D hu
  have hq := pairing U D S hu
  rw [mul_comm (Real.sqrt (D * Dᴴ).trace.re)] at hq
  have he := congrArg (fun Z : Sq n ↦ (Uᴴ * Z).trace.re) sum
  simp only [Matrix.mul_add, trace_add, Complex.add_re, habs] at he
  have bound : (CFC.abs (A - B)).trace.re ≤
      Real.sqrt (S * Sᴴ).trace.re * Real.sqrt (D * Dᴴ).trace.re := by
    linarith only [hp, hq, he]
  have hpos (X : Sq n) : 0 ≤ (X * Xᴴ).trace.re :=
    (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose X).trace_nonneg).1
  have ha' : 0 ≤ (CFC.abs (A - B)).trace.re :=
    (Complex.nonneg_iff.mp (nonneg_iff_posSemidef.mp (CFC.abs_nonneg _)).trace_nonneg).1
  have hsquare := pow_le_pow_left₀ ha' bound 2
  rw [mul_pow, Real.sq_sqrt (hpos _), Real.sq_sqrt (hpos _)] at hsquare
  have cyc := trace_mul_comm Q P
  simp only [S, D, conjTranspose_add, conjTranspose_sub, ph, qh, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_add, Matrix.mul_sub, pp, qq, trace_add, trace_sub, cyc, Complex.add_re,
    Complex.sub_re] at hsquare
  change (CFC.abs (A - B)).trace.re ^ 2 + 4 * (P * Q).trace.re ^ 2 ≤ _
  rw [trace_add, Complex.add_re]
  nlinarith only [hsquare]

end Matrix
