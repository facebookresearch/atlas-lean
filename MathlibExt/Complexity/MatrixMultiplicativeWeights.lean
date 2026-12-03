/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import MathlibExt.LinearAlgebra.Matrix.GoldenThompson

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import MathlibExt.LinearAlgebra.Matrix.GoldenThompsonInequality
import MathlibExt.LinearAlgebra.Matrix.HermitianTraceExp
import MathlibExt.LinearAlgebra.Matrix.PosSemidefDeterminant

/-!
# Matrix multiplicative weights with losses in the unit interval

For any positive learning rate, the normalized exponential update on a finite, nonempty
complex matrix index type satisfies a regret bound with coefficient `1 - exp (-η)` when
all losses lie between zero and the identity in the Loewner order. The comparator is an
arbitrary positive semidefinite matrix of trace one, including singular matrices.

## References

* Sanjeev Arora, Elad Hazan, Satyen Kale, *The Multiplicative Weights Update Method:
  a Meta-Algorithm and Applications*, Theory of Computing 8 (2012), 121–164, §5, Figure 4
  (p. 156) and the trace-potential discussion before Theorem 5.1 (pp. 156–157).
* Rahul Jain, Zhengfeng Ji, Sarvagya Upadhyay, John Watrous, *QIP = PSPACE*, Journal of the
  ACM 58(6) (2011), Article 30, §4, Eqs. (8)–(9) (the trace-potential step).
-/

public section

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix NormedSpace

namespace MathlibExt.Complexity.MatrixMultiplicativeWeights

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : ℕ}

private def lossSum (M : Fin T → Matrix ι ι ℂ) (t : ℕ) : Matrix ι ι ℂ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < t), M s

omit [Fintype ι] [DecidableEq ι] in
private theorem lossSum_succ (M : Fin T → Matrix ι ι ℂ) (t : Fin T) :
    lossSum M (t.val + 1) = lossSum M t.val + M t := by
  classical
  have h : Finset.univ.filter (fun s : Fin T => s.val < t.val + 1) =
      insert t (Finset.univ.filter (fun s : Fin T => s.val < t.val)) := by
    ext s
    simp [le_iff_lt_or_eq, Fin.ext_iff, or_comm]
  rw [lossSum, h, Finset.sum_insert (by simp), add_comm]
  rfl

/-- **Normalized matrix multiplicative weights iterate.** On a nonempty finite index type,
form `W = exp (-η • ∑_{s < t} M s)` and return `(Re tr W)⁻¹ • W`. For Hermitian losses the
trace is positive real, so this is normalization by the trace. Rounds are zero-based; the sum
for `t = 0` is zero and for `t ≥ T` it contains all the losses. The definition is total even for
non-Hermitian inputs (the inverse of zero is zero). See Arora, Hazan and Kale, §5, Figure 4. -/
noncomputable def iterate [Nonempty ι] (M : Fin T → Matrix ι ι ℂ) (η : ℝ) (t : ℕ) :
    Matrix ι ι ℂ :=
  let W := exp ((-η) • lossSum M t)
  W.trace.re⁻¹ • W

/- The defining equation, stated using the explicit sum so clients need not unfold the update. -/
theorem iterate_eq [Nonempty ι] (M : Fin T → Matrix ι ι ℂ) (η : ℝ) (t : ℕ) :
    iterate M η t =
      let W := exp ((-η) • ∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < t), M s)
      W.trace.re⁻¹ • W := by
  simp only [iterate, lossSum]

private theorem exp_chord {M : Matrix ι ι ℂ} (hM : 0 ≤ M) (hM' : M ≤ 1) (η : ℝ) :
    exp ((-η) • M) ≤ 1 - (1 - Real.exp (-η)) • M := by
  let c : ℝ := 1 - Real.exp (-η)
  have h := hM.posSemidef.isHermitian
  have hlo : ∀ x ∈ spectrum ℝ M, 0 ≤ x :=
    (algebraMap_le_iff_le_spectrum (r := (0 : ℝ)) h.isSelfAdjoint).mp (by simpa using hM)
  have hhi : ∀ x ∈ spectrum ℝ M, x ≤ 1 :=
    (le_algebraMap_iff_spectrum_le (r := (1 : ℝ)) h.isSelfAdjoint).mp (by simpa using hM')
  have hline : cfc (fun x : ℝ => 1 - c * x) M = 1 - c • M := by
    rw [cfc_sub (fun _ : ℝ => 1) (fun x => c * x) M, cfc_const_one ℝ M,
      cfc_const_mul_id c M h.isSelfAdjoint]
  rw [h.exp_smul_eq_cfc, ← hline]
  refine cfc_mono (f := fun x : ℝ => Real.exp (-η * x)) (g := fun x => 1 - c * x) ?_
  intro x hx
  have hx0 := hlo x hx
  have hx1 := hhi x hx
  have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-η))
    (sub_nonneg.mpr hx1) hx0 (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
  calc
    Real.exp (-η * x) = Real.exp (x * -η) := by rw [mul_comm]
    _ ≤ (1 - x) + x * Real.exp (-η) := hc
    _ = 1 - c * x := by dsimp [c]; ring

omit [DecidableEq ι] in
private theorem trace_pair_mono {A B W : Matrix ι ι ℂ} (h : A ≤ B) (hW : W.PosSemidef) :
    (W * A).trace.re ≤ (W * B).trace.re := by
  have hPSD := Matrix.le_iff.mp h
  let e := (Fintype.equivFin ι).symm
  have hpos := Matrix.PosSemidef.trace_mul_nonneg_re (hW.submatrix e) (hPSD.submatrix e)
  rw [Matrix.submatrix_mul_equiv W (B - A) e e e] at hpos
  have ht : ((W * (B - A)).submatrix e e).trace = (W * (B - A)).trace :=
    Equiv.sum_comp e (fun i => (W * (B - A)) i i)
  rw [ht] at hpos
  simpa only [mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] using hpos

private theorem trace_exp_comparator [Nonempty ι] {A σ : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hσ : σ.PosSemidef) (htr : σ.trace = 1) :
    Real.exp (A * σ).trace.re ≤ (exp A).trace.re := by
  have hb : A ≤ hA.lambdaMax • (1 : Matrix ι ι ℂ) := by
    have hh := le_algebraMap_of_spectrum_le (a := A) (r := hA.lambdaMax)
      (fun x hx => by
        rw [hA.spectrum_real_eq_range_eigenvalues] at hx
        obtain ⟨i, rfl⟩ := hx
        exact hA.eigenvalues_le_lambdaMax i) hA.isSelfAdjoint
    simpa [Algebra.algebraMap_eq_smul_one] using hh
  have hm := trace_pair_mono hb hσ
  rw [Matrix.trace_mul_comm σ A, Matrix.mul_smul, mul_one, Matrix.trace_smul, htr] at hm
  have he := hA.exp_mul_lambdaMax_le_re_trace_exp (1 : ℝ)
  rw [one_mul, one_smul] at he
  exact (Real.exp_le_exp.mpr (by simpa using hm)).trans he

/-- **Regret of matrix multiplicative weights.** Let `M` be `T` losses on a finite nonempty
index type of cardinality `D`, with `0 ⪯ M t ⪯ I` for each round. For any real `η > 0` and any
positive semidefinite comparator `σ` of trace one, the sum of the learner's losses, multiplied by
`1 - exp (-η)`, is at most `η` times the comparator's cumulative loss plus `log D`. Each loss
pairing is the real part of the trace of the matrix product. The normalized exponential iterate
uses only strictly earlier losses, and an empty run has zero cumulative losses. This is the
positive-loss chord version of the potential argument discussed in Arora, Hazan and Kale, §5,
pp. 156–157, using the update of Figure 4. Unlike the bound stated in Theorem 5.1 there, it
has an exact exponential coefficient and does not require an upper bound on `η`. The
comparator need not be invertible. -/
theorem regret [Nonempty ι] (M : Fin T → Matrix ι ι ℂ) (η : ℝ) (_hη : 0 < η)
    (hM : ∀ t, 0 ≤ M t ∧ M t ≤ 1) {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef)
    (htr : σ.trace = 1) :
    (1 - Real.exp (-η)) * (∑ t, (M t * iterate M η t.val).trace.re) ≤
      η * (∑ t, (M t * σ).trace.re) + Real.log (Fintype.card ι) := by
  classical
  let A (t : ℕ) := (-η) • lossSum M t
  let Φ (t : ℕ) := (exp (A t)).trace.re
  let c := 1 - Real.exp (-η)
  have hlossSum (t : ℕ) : (lossSum M t).IsHermitian :=
    (Matrix.posSemidef_sum _ fun i _ => (hM i).1.posSemidef).isHermitian
  have hA (t : ℕ) : (A t).IsHermitian := (IsSelfAdjoint.all (-η)).smul (hlossSum t)
  have hΦ (t : ℕ) : 0 < Φ t := by
    simpa [Φ] using (hA t).re_trace_exp_pos (1 : ℝ)
  have hstep (t : Fin T) : Real.log (Φ (t.val + 1)) - Real.log (Φ t.val) ≤
      -(c * (M t * iterate M η t.val).trace.re) := by
    let W := exp (A t.val)
    have hW : W.PosSemidef := by
      change (exp ((-η) • lossSum M t.val)).PosSemidef
      rw [(hlossSum t.val).exp_smul_eq_cfc]
      exact (cfc_nonneg (f := fun x : ℝ => Real.exp (-η * x))
        (fun x _ => (Real.exp_pos _).le)).posSemidef
    have hnext : A (t.val + 1) = A t.val + (-η) • M t := by
      simp only [A, lossSum_succ, smul_add]
    have hGT := LinearAlgebra.Matrix.GoldenThompsonWanted.golden_thompson (hA t.val)
      ((IsSelfAdjoint.all (-η)).smul (hM t).1.posSemidef.isHermitian)
    have hh : Φ (t.val + 1) ≤ Φ t.val - c * (M t * W).trace.re := by
      calc
        Φ (t.val + 1) ≤ (W * exp ((-η) • M t)).trace.re := by
          simpa only [Φ, hnext] using (Complex.le_def.mp hGT).1
        _ ≤ (W * (1 - c • M t)).trace.re := trace_pair_mono
          (exp_chord (hM t).1 (hM t).2 η) hW
        _ = Φ t.val - c * (M t * W).trace.re := by
          rw [mul_sub, mul_one, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
            Complex.sub_re, Complex.smul_re, Matrix.trace_mul_comm W (M t)]
          rfl
    have hpair : (M t * iterate M η t.val).trace.re = (M t * W).trace.re / Φ t.val := by
      unfold iterate
      rw [Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, div_eq_inv_mul]
      rfl
    rw [← Real.log_div (hΦ (t.val + 1)).ne' (hΦ t.val).ne', hpair]
    apply (Real.log_le_sub_one_of_pos (div_pos (hΦ _) (hΦ _))).trans
    have hdiv := (div_le_div_iff_of_pos_right (hΦ t.val)).mpr hh
    rw [sub_div, div_self (hΦ t.val).ne', mul_div_assoc] at hdiv
    linarith
  have hs : (∑ t : Fin T, (Real.log (Φ (t.val + 1)) - Real.log (Φ t.val))) ≤
      -(c * ∑ t : Fin T, (M t * iterate M η t.val).trace.re) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun t _ => hstep t)
  rw [Fin.sum_univ_eq_sum_range (fun s => Real.log (Φ (s + 1)) - Real.log (Φ s)),
    Finset.sum_range_sub (fun s => Real.log (Φ s))] at hs
  have hzero : Φ 0 = Fintype.card ι := by simp [Φ, A, lossSum]
  rw [hzero] at hs
  have hend : A T = (-η) • ∑ t, M t := by simp [A, lossSum]
  have hcomp := trace_exp_comparator (hA T) hσ htr
  have hlog := Real.log_le_log (Real.exp_pos _) hcomp
  rw [Real.log_exp] at hlog
  have htrace : (A T * σ).trace.re = -η * ∑ t, (M t * σ).trace.re := by
    rw [hend, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, Finset.sum_mul,
      Matrix.trace_sum, Complex.re_sum]
    rfl
  rw [htrace] at hlog
  change -η * ∑ t, (M t * σ).trace.re ≤ Real.log (Φ T) at hlog
  linarith

end MathlibExt.Complexity.MatrixMultiplicativeWeights
