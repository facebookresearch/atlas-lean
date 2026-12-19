/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.Channels
import MathlibExt.Analysis.Matrix.NormalSpectralTheorem
import QuantumInfo.States.Mixed.TraceDistance
import QuantumInfo.States.Ensemble
import QuantumInfo.ForMathlib.HermitianMat.Proj
import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# One-shot discrimination of two unitary channels

## i. Overview

An unknown gate is either $U$ or $V$, with equal prior probabilities. One input state and one
binary POVM are chosen. A finite ancilla of any size, even entangled with the input, does not
improve on a suitable pure input on the system alone.

## ii. Key results

`minimum_overlap` identifies the least modulus of the relative-unitary expectation with the
distance $\delta$ from zero to the convex hull of its spectrum. `optimal_success` gives the
maximum one-use success $(1+\sqrt{1-\delta^2})/2$, an ancilla-free optimizer, and the condition
for perfect discrimination.

## iii. Table of contents

* A. Equal-prior binary measurements and trace distance
* B. Convex combinations of the relative unitary's eigenvalues
* C. Joint inputs and unitary channels
* D. The attained overlap and discrimination optima

## iv. References

A. Acín, *Statistical distinguishability between unitary operations*, Physical Review Letters 87
(2001), 177901, [DOI](https://doi.org/10.1103/PhysRevLett.87.177901), read in
arXiv:quant-ph/0102064v2, §II.A, (13)–(17), p. 3, and §III, (28)–(29), p. 5. Acín minimizes
the squared overlap and states that an unentangled input suffices. The equal-prior minimum-error
success formula for arbitrary binary POVMs is proved here.
-/

@[expose] public section

noncomputable section

open Matrix HermitianMat Complex Real Ensemble
open scoped Matrix ComplexOrder Kronecker RealInnerProductSpace MState

namespace UnitaryDiscrimination

/-! ## A. Equal-prior binary measurements and trace distance -/

variable {d k : Type*} [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]

private abbrev M (d : Type*) := Matrix d d ℂ

private abbrev H (d : Type*) := HermitianMat d ℂ

/-- **Equal-prior success of a binary state test.** The two density states have probability one
half each. Interpret the first outcome as a guess of the first state and the second outcome as
a guess of the second state, and average the two probabilities of a correct guess.

Source: A. Acín, *Statistical distinguishability between unitary operations*, Physical Review
Letters 87 (2001), 177901, [DOI](https://doi.org/10.1103/PhysRevLett.87.177901), read in
[arXiv:quant-ph/0102064v2, (5)–(9), p. 2](https://arxiv.org/pdf/quant-ph/0102064v2#page=2)
for the POVM outcome probabilities and the overlap criterion. The equal-prior correct-guess
payoff used here is distinct from the fidelity optimized in that paper. -/
def equalPriorSuccess (ρ τ : MState d) (P : POVM Bool d) : ℝ :=
  ((P.measure ρ false : ℝ) + (P.measure τ true : ℝ)) / 2

private lemma effect_sum (P : POVM Bool d) : P.mats true = 1 - P.mats false := by
  have hh := P.normalized; rw [Fintype.sum_bool] at hh; exact eq_sub_of_add_eq hh

private lemma succ_eq (ρ τ : MState d) (P : POVM Bool d) :
    equalPriorSuccess ρ τ P = (1 + inner ℝ (P.mats false) (ρ.M-τ.M))/2 := by
  change (inner ℝ (P.mats false) ρ.M + inner ℝ (P.mats true) τ.M)/2 = _
  rw [effect_sum, HermitianMat.inner_sub_left, HermitianMat.inner_sub_right,
    HermitianMat.one_inner, τ.tr]
  ring

private def spectralTest (D : H d) : POVM Bool d where
  mats b := if b then 1 - HermitianMat.projLE 0 D else HermitianMat.projLE 0 D
  nonneg b := by
    cases b
    · exact HermitianMat.projLE_nonneg _ _
    · exact sub_nonneg.mpr (HermitianMat.projLE_le_one _ _)
  normalized := by rw [Fintype.sum_bool]; simp

private lemma opt_ip (D : H d) : inner ℝ (HermitianMat.projLE 0 D) D = D⁺.trace := by
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.trace_eq_re_trace]
  congr 2
  rw [HermitianMat.projLE_zero_cfc, D.posPart_eq_cfc_ite]
  nth_rw 2 [← D.cfc_id]
  rw [← HermitianMat.mat_cfc_mul_apply]; congr 2; funext x; split <;> simp_all

private lemma trEigen (ρ τ : MState d) :
    TrDistance ρ τ = (1/2 : ℝ)*∑ i, |(ρ.M-τ.M).H.eigenvalues i| := by
  unfold TrDistance
  rw [Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues (ρ.Hermitian.sub τ.Hermitian)]
  rfl

private lemma helstrom (ρ τ : MState d) :
    IsGreatest (Set.range (equalPriorSuccess ρ τ)) ((1+TrDistance ρ τ)/2) := by
  let D := ρ.M - τ.M
  have hT : D.trace = 0 := by simp [D, HermitianMat.trace_sub]
  have hpos : D⁺.trace = TrDistance ρ τ := by
    rw [trEigen ρ τ]; change _ = (1/2 : ℝ)*∑ i, |D.H.eigenvalues i|
    rw [HermitianMat.posPart_eq_cfc_max, HermitianMat.trace_cfc_eq]
    have e : ∀ i, max (D.H.eigenvalues i) 0 = (|D.H.eigenvalues i|+ D.H.eigenvalues i)/2 := by
      intro i; cases le_total 0 (D.H.eigenvalues i) <;> simp_all [abs_of_nonneg, abs_of_nonpos]
    simp_rw [e]; rw [← Finset.sum_div, Finset.sum_add_distrib, D.sum_eigenvalues_eq_trace, hT]; ring
  refine ⟨⟨spectralTest D, ?_⟩, ?_⟩
  · rw [succ_eq]; change (1+inner ℝ (HermitianMat.projLE 0 D) D)/2 = _; rw [opt_ip, hpos]
  · rintro _ ⟨P, rfl⟩; rw [succ_eq]
    have hle : P.mats false ≤ 1 := sub_nonneg.mp (effect_sum P ▸ P.nonneg true)
    have h := HermitianMat.inner_mono (P.nonneg false) D.posPart_le
    have h' := HermitianMat.inner_mono' D.posPart_nonneg hle
    rw [HermitianMat.one_inner, hpos] at h'; change (1+inner ℝ (P.mats false) D)/2 ≤ _; linarith

private lemma compress (ψ : Ket d) (A : M d) :
    (MState.pure ψ).m * A * (MState.pure ψ).m =
      ((MState.pure ψ).m * A).trace • (MState.pure ψ).m := by
  let v := (ψ : d → ℂ); let w := ((ψ : Bra d) : d → ℂ)
  change vecMulVec v w * A * vecMulVec v w = (vecMulVec v w * A).trace • vecMulVec v w
  rw [Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec]; ext i j
  simp [Matrix.vecMulVec, Matrix.smul_apply, smul_eq_mul, dotProduct_comm, mul_comm,
    mul_left_comm, mul_assoc]

private lemma trpure (ψ φ : Ket d) :
    TrDistance (MState.pure ψ) (MState.pure φ) =
      √(1 - inner ℝ (MState.pure ψ).M (MState.pure φ).M) := by
  let P := MState.pure ψ; let Q := MState.pure φ; let D := P.M - Q.M; let s := inner ℝ P.M Q.M
  have hs : s ≤ 1 := by simpa [s] using HermitianMat.inner_le_mul_trace P.nonneg Q.nonneg
  have hPQ : (P.m * Q.m).trace = (s : ℂ) := (HermitianMat.inner_eq_trace_rc P.M Q.M).symm
  have hQP : (Q.m * P.m).trace = (s : ℂ) := (Matrix.trace_mul_comm ..).trans hPQ
  have hP : P.m * P.m = P.m := MState.pure_mul_self _
  have hQ : Q.m * Q.m = Q.m := MState.pure_mul_self _
  have hpqp : P.m * Q.m * P.m = (s : ℂ) • P.m := by rw [← hPQ]; exact compress _ _
  have hqpq : Q.m * P.m * Q.m = (s : ℂ) • Q.m := by rw [← hQP]; exact compress _ _
  -- For rank-one inputs the only possible nonzero eigenvalues of the difference are ±t.
  have h3 : D^(3 : ℕ) = (1-s) • D := by
    apply Subtype.ext
    change (D^(3 : ℕ)).mat = ((1-s) • D).mat
    rw [HermitianMat.mat_pow, HermitianMat.mat_smul]
    change (P.m-Q.m)^3 = (1-s) • (P.m-Q.m)
    calc
      _ = P.m*P.m*P.m - P.m*P.m*Q.m - P.m*Q.m*P.m + P.m*(Q.m*Q.m) -
          Q.m*(P.m*P.m) + Q.m*P.m*Q.m + Q.m*Q.m*P.m - Q.m*Q.m*Q.m := by noncomm_ring
      _ = _ := by rw [hpqp, hqpq]; simp_rw [hP, hQ]; ext i j; simp [Matrix.smul_apply,
        Complex.real_smul]; ring
  have h2 : (D^(2 : ℕ)).trace = 2*(1-s) := by
    rw [HermitianMat.trace_eq_re_trace, HermitianMat.mat_pow]; change ((P.m-Q.m)^2).trace.re = _
    rw [sq, sub_mul, mul_sub, mul_sub, hP, hQ]
    simp only [Matrix.trace_sub, hPQ, hQP, P.tr', Q.tr']
    simp
    ring
  have ev (i : d) : (D.H.eigenvalues i)^3 = (1-s)*D.H.eigenvalues i := by
    rw [← HermitianMat.cfc_pow, ← HermitianMat.cfc_const_mul_id] at h3
    apply ((D.cfc_eq_cfc_iff_eqOn _ _).mp h3)
    rw [D.H.spectrum_real_eq_range_eigenvalues]
    exact Set.mem_range_self _
  let t := √(1-s)
  have ht : t^2 = 1-s := Real.sq_sqrt (by linarith)
  have hval (i : d) : |D.H.eigenvalues i| * t = (D.H.eigenvalues i)^2 := by
    have h := ev i; rw [← ht] at h; by_cases hz : D.H.eigenvalues i = 0
    · simp [hz]
    · have hh : (D.H.eigenvalues i)^2 = t^2 := by apply (mul_right_cancel₀ hz); nlinarith only [h]
      have he := abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp hh)
      rw [abs_of_nonneg (show 0 ≤ t from Real.sqrt_nonneg _)] at he
      rw [he, hh, sq]
  rw [trEigen (MState.pure ψ) (MState.pure φ)]; change (1/2 : ℝ)*∑ i, |D.H.eigenvalues i| = t
  by_cases hz : t = 0
  · have h0 (i : d) : D.H.eigenvalues i = 0 := by
      have a := hval i; rw [hz, mul_zero] at a; nlinarith
    simp [h0, hz]
  · apply mul_right_cancel₀ hz
    rw [mul_assoc, Finset.sum_mul]
    simp_rw [hval]
    rw [← HermitianMat.cfc_pow, HermitianMat.trace_cfc_eq] at h2
    nlinarith

/-! ## B. Convex combinations of the relative unitary's eigenvalues -/

private abbrev U (d : Type*) [Fintype d] [DecidableEq d] := Matrix.unitaryGroup d ℂ

private lemma pure_rotate (T : U d) (ψ : Ket d) : ∃ η, (MState.pure ψ).uConj T = MState.pure η := by
  apply ((MState.pure ψ).uConj T).pure_iff_purity_one.mpr
  change inner Prob ((MState.pure ψ).uConj T) ((MState.pure ψ).uConj T) = 1
  rw [MState.inner_uConj]; exact ((MState.pure ψ).pure_iff_purity_one.mp ⟨ψ, rfl⟩)

private lemma rotmat (ρ : MState d) (T : U d) : (ρ.uConj T).m = T.val * ρ.m * T.valᴴ := rfl

omit [DecidableEq d] in
private lemma convex_iff (v : d → ℂ) (z : ℂ) : z ∈ convexHull ℝ (Set.range v) ↔
    ∃ w : d → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∑ i, (w i : ℂ)*v i) = z := by
  classical
  rw [convexHull_range_eq_exists_affineCombination]; constructor
  · rintro ⟨s, w, hw, hs, h⟩; let p i := if i ∈ s then w i else 0
    refine ⟨p, fun i ↦ by dsimp [p]; split <;> simp_all, ?_, ?_⟩
    · simpa [p, Finset.sum_ite_mem] using hs
    · rw [← h, Finset.affineCombination_eq_linear_combination _ _ _ hs]
      simp [p, apply_ite, ite_mul, Complex.real_smul, Finset.sum_ite_mem]
  · rintro ⟨w, hw, hs, rfl⟩; refine ⟨Finset.univ, w, fun i _ ↦ hw i, hs, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hs]; simp [Complex.real_smul]

private lemma weights (ρ : MState d) : (∀ i, 0 ≤ (ρ.m i i).re) ∧ ∑ i, (ρ.m i i).re = 1 := by
  refine ⟨fun i ↦ (Complex.nonneg_iff.mp (ρ.psd.diag_nonneg (i := i))).1, ?_⟩
  simpa only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.one_re] using
    congrArg Complex.re ρ.tr'

private lemma diagval (ρ : MState d) (v : d → ℂ) :
    (ρ.m * Matrix.diagonal v).trace = ∑ i, ((ρ.m i i).re:ℂ)*v i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  congr 1; apply Complex.ext
  · simp
  · exact (ρ.M.im_diag_eq_zero i).trans (Complex.ofReal_im _).symm

private def rootKet (w : d → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) : Ket d :=
  ⟨fun i ↦ ((√(w i) : ℝ) : ℂ), by simp [Real.sq_sqrt (hw _), hs]⟩

private lemma rootWeight (w : d → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (i : d) :
    ((MState.pure (rootKet w hw hs)).m i i).re = w i := by
  simp [MState.pure_apply, rootKet, Ket.apply, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw i)]

private def hull (W : U d) := convexHull ℝ (spectrum ℂ W.val)

private lemma geometry (W : U d) :
    (∀ ρ : MState d, (ρ.m * W.val).trace ∈ hull W) ∧
    (∀ z ∈ hull W, ∃ ψ : Ket d, ((MState.pure ψ).m * W.val).trace = z) ∧
    IsCompact (hull W) := by
  have normW : IsStarNormal W.val := ⟨by
    change star W.val * W.val = W.val * star W.val
    rw [Unitary.star_mul_self_of_mem W.prop, Unitary.mul_star_self_of_mem W.prop]⟩
  obtain ⟨B, hB, v, hv⟩ := Matrix.exists_unitary_diagonal_of_isStarNormal normW
  let T : U d := ⟨B, hB⟩
  have hR : B * Bᴴ = 1 := Unitary.mul_star_self_of_mem hB
  have hs : spectrum ℂ W.val = Set.range v := by
    rw [← spectrum_diagonal, ← hv]
    exact (Unitary.spectrum_star_left_conjugate (R := ℂ) (U := T)).symm
  have he (X : M d) : ((B * X * Bᴴ) * W.val).trace = (X * Matrix.diagonal v).trace := by
    rw [← hv]; conv_lhs => rw [Matrix.mul_assoc B X, Matrix.mul_assoc, Matrix.trace_mul_comm B]
    simp only [Matrix.mul_assoc, Matrix.star_eq_conjTranspose]
  unfold hull; rw [hs]; refine ⟨?_, ?_, (Set.finite_range _).isCompact_convexHull ℝ⟩
  · intro ρ; let S := ρ.uConj (star T); apply (convex_iff ..).mpr
    refine ⟨fun i ↦ (S.m i i).re, (weights S).1, (weights S).2, ?_⟩
    rw [← diagval, ← he]; have hback : B * S.m * Bᴴ = ρ.m := by
      change B * (Bᴴ * ρ.m * Bᴴᴴ) * Bᴴ = _
      rw [Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR,
        one_mul, Matrix.mul_assoc, hR, mul_one]
    rw [hback]
  · intro z hz; obtain ⟨w, hw, hn, rfl⟩ := (convex_iff ..).mp hz
    let ψ := rootKet w hw hn; obtain ⟨η, hη⟩ := pure_rotate T ψ; refine ⟨η, ?_⟩
    rw [← hη, rotmat]; change ((B*(MState.pure ψ).m*Bᴴ)*W.val).trace = _
    rw [he, diagval]; simp_rw [show ∀ i, ((MState.pure ψ).m i i).re = w i from rootWeight w hw hn]

private def delta (W : U d) := Metric.infDist 0 (hull W)

private lemma least [Nonempty d] (W : U d) :
    IsLeast (Set.range fun ψ : Ket d ↦ ‖((MState.pure ψ).m * W.val).trace‖) (delta W) := by
  obtain ⟨hmem, hcover, hcompact⟩ := geometry W
  have hne := Set.nonempty_of_mem (hmem (MState.uniform : MState d))
  obtain ⟨z, hz, he⟩ := hcompact.exists_infDist_eq_dist hne 0; obtain ⟨ψ, hψ⟩ := hcover z hz
  refine ⟨⟨ψ, ?_⟩, ?_⟩
  · change ‖((MState.pure ψ).m * W.val).trace‖ = Metric.infDist 0 (hull W)
    rw [hψ, he, dist_zero_left]
  · rintro _ ⟨φ, rfl⟩
    simpa [delta, dist_zero_left] using
      Metric.infDist_le_dist_of_mem (x := (0 : ℂ)) (hmem (MState.pure φ))

/-! ## C. Joint inputs and unitary channels -/

private def rel (U V : Matrix.unitaryGroup d ℂ) := star U * V

private lemma overlap (ψ : Ket d) (U V : Matrix.unitaryGroup d ℂ) :
    inner ℝ ((MState.pure ψ).uConj U).M ((MState.pure ψ).uConj V).M =
      ‖((MState.pure ψ).m * (rel U V).val).trace‖ ^ 2 := by
  let P := (MState.pure ψ).m; let W := U.valᴴ * V.val
  have hP : Pᴴ = P := (MState.pure ψ).Hermitian.eq
  have cyc : ((U.val * P * U.valᴴ) * (V.val * P * V.valᴴ)).trace = (P * W * P * Wᴴ).trace := by
    simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm U.val]
    simp only [Matrix.mul_assoc]
  have hconj : (P * Wᴴ).trace = star ((P * W).trace) := by
    calc
      _ = (Wᴴ * P).trace := Matrix.trace_mul_comm ..
      _ = (P*W)ᴴ.trace := by rw [Matrix.conjTranspose_mul P W, hP]
      _ = _ := Matrix.trace_conjTranspose _
  rw [HermitianMat.inner_eq_re_trace]
  change ((U.val * P * U.valᴴ) * (V.val * P * V.valᴴ)).trace.re = ‖(P * W).trace‖ ^ 2
  rw [cyc, show P * W * P = (P * W).trace • P from compress _ _, Matrix.smul_mul,
    Matrix.trace_smul, hconj, smul_eq_mul, ← Complex.normSq_eq_norm_sq]
  simp [RCLike.star_def, Complex.mul_conj]

private def valNoAnc (U V : Matrix.unitaryGroup d ℂ) (ρ : MState d) (P : POVM Bool d) :=
  equalPriorSuccess (CPTPMap.ofUnitary U ρ) (CPTPMap.ofUnitary V ρ) P

private def payoff (x : ℝ) := (1+√(1-x^2))/2

private lemma orbit (U V : Matrix.unitaryGroup d ℂ) (ψ : Ket d) :
    IsGreatest (Set.range (valNoAnc U V (MState.pure ψ)))
      (payoff ‖((MState.pure ψ).m*(rel U V).val).trace‖) := by
  let P := MState.pure ψ
  obtain ⟨x, hx⟩ := pure_rotate U ψ; obtain ⟨y, hy⟩ := pure_rotate V ψ
  have ht := trpure x y; rw [← hx, ← hy, overlap] at ht
  change IsGreatest (Set.range (equalPriorSuccess (P.uConj U) (P.uConj V))) _
  have eq : TrDistance (P.uConj U) (P.uConj V) = √(1 - ‖(P.m * (rel U V).val).trace‖^2) := ht
  simpa only [eq, payoff] using helstrom (P.uConj U) (P.uConj V)

private def liftU (U : Matrix.unitaryGroup d ℂ) (k : Type*) [Fintype k] [DecidableEq k] :
    Matrix.unitaryGroup (d × k) ℂ :=
  ⟨U.val ⊗ₖ (1 : M k), by constructor <;> simp [← Matrix.mul_kronecker_mul]⟩

private lemma lift_rel (U V : Matrix.unitaryGroup d ℂ) :
    (rel (liftU U k) (liftU V k)).val = (rel U V).val ⊗ₖ (1:M k) := by
  change (U.val ⊗ₖ (1 : M k))ᴴ * (V.val ⊗ₖ (1 : M k)) = (U.valᴴ * V.val) ⊗ₖ (1 : M k)
  rw [Matrix.kroneckerMap_conjTranspose, ← Matrix.mul_kronecker_mul]; simp

private lemma tr_reduce (ρ : MState (d × k)) (W : M d) :
    (ρ.m * (W ⊗ₖ (1:M k))).trace = (ρ.traceRight.m * W).trace := by
  change _ = (ρ.m.traceRight * W).trace
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, Matrix.traceRight, Matrix.of_apply, Finset.sum_mul]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]

private lemma lift_channel (U : Matrix.unitaryGroup d ℂ) (ρ : MState (d × k)) :
    ((CPTPMap.ofUnitary U).prod (CPTPMap.id (dIn := k))) ρ = (CPTPMap.ofUnitary (liftU U k)) ρ := by
  apply MState.ext_m
  change ((MatrixMap.conj U.val).kron (LinearMap.id : MatrixMap k k ℂ)) ρ.m = _
  have h : (LinearMap.id : MatrixMap k k ℂ) = MatrixMap.conj 1 := by
    ext X i j; simp [MatrixMap.conj]
  rw [h, MatrixMap.conj_kron]; rfl

private lemma pure_bound (U V : Matrix.unitaryGroup d ℂ) (ψ : Ket (d × k))
    (P : POVM Bool (d × k)) :
    valNoAnc (liftU U k) (liftU V k) (MState.pure ψ) P ≤ payoff (delta (rel U V)) := by
  let ρ := MState.pure ψ; let W := rel U V
  have hh := (orbit (liftU U k) (liftU V k) ψ).2 ⟨P, rfl⟩
  rw [lift_rel, tr_reduce] at hh
  apply le_trans hh
  unfold payoff
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply add_le_add_right
  apply Real.sqrt_le_sqrt
  apply sub_le_sub_left
  have hz := (geometry W).1 ρ.traceRight
  have hmin := Metric.infDist_le_dist_of_mem (x := (0 : ℂ)) hz
  rw [dist_zero_left] at hmin
  exact pow_le_pow_left₀ Metric.infDist_nonneg hmin 2

private lemma linear_score (U V : Matrix.unitaryGroup d ℂ) (P : POVM Bool d) :
    ∃ L : M d →ₗ[ℝ] ℝ,
    ∀ ρ, valNoAnc U V ρ P = L ρ.m := by
  let g (u : Matrix.unitaryGroup d ℂ) (b : Bool) (X : M d) : ℝ :=
    ((P.mats b).mat * (u.val * X * u.valᴴ)).trace.re
  let L : M d →ₗ[ℝ] ℝ := {
    toFun X := (g U false X + g V true X)/2
    map_add' X Y := by simp [g, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]; ring
    map_smul' r X := by simp [g, Matrix.trace_smul, Complex.real_smul, smul_eq_mul]; ring }
  refine ⟨L, fun ρ ↦ ?_⟩
  change (inner ℝ (P.mats false) (ρ.uConj U).M + inner ℝ (P.mats true) (ρ.uConj V).M)/2 = _
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]; rfl

private lemma mixed_bound (U V : Matrix.unitaryGroup d ℂ) (ρ : MState (d × k))
    (P : POVM Bool (d × k)) :
    valNoAnc (liftU U k) (liftU V k) ρ P ≤ payoff (delta (rel U V)) := by
  obtain ⟨L, hL⟩ := linear_score (liftU U k) (liftU V k) P
  -- With a fixed final POVM the score is linear in the joint input density matrix.
  let e := spectral_ensemble ρ
  have he : ρ.m = ∑ i, (e.distr i : ℝ) • (MState.pure (e.states i)).m :=
    (congrArg MState.m (spectral_ensemble_mix (ρ := ρ))).symm.trans (mix_of _)
  rw [hL, he, map_sum]; simp_rw [map_smul, ← hL, smul_eq_mul]
  calc
    _ ≤ ∑ i, (e.distr i : ℝ) * payoff (delta (rel U V)) := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (pure_bound _ _ _ _) Prob.zero_le_coe
    _ = _ := by rw [← Finset.sum_mul, e.distr.normalized, one_mul]

private lemma dotTrace (ψ : Ket d) (A : M d) : ((MState.pure ψ).m * A).trace =
    star (ψ : d → ℂ) ⬝ᵥ (A *ᵥ (ψ : d → ℂ)) := by
  change (vecMulVec (ψ : d → ℂ) (star (ψ : d → ℂ)) * A).trace = _
  rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, Matrix.dotProduct_mulVec, dotProduct_comm]

private def assisted (U V : Matrix.unitaryGroup d ℂ) (ρ : MState (d × k))
    (P : POVM Bool (d × k)) :=
  equalPriorSuccess (((CPTPMap.ofUnitary U).prod (CPTPMap.id (dIn := k))) ρ)
    (((CPTPMap.ofUnitary V).prod (CPTPMap.id (dIn := k))) ρ) P

private lemma noanc_witness [Nonempty d] (U V : Matrix.unitaryGroup d ℂ) :
    ∃ ψ : Ket d, ∃ P : POVM Bool d, ‖((MState.pure ψ).m * (rel U V).val).trace‖ = delta (rel U V) ∧
      valNoAnc U V (MState.pure ψ) P = payoff (delta (rel U V)) := by
  obtain ⟨ψ, hψ⟩ := (least (rel U V)).1
  change ‖((MState.pure ψ).m * (rel U V).val).trace‖ = _ at hψ
  obtain ⟨P, hP⟩ := (orbit U V ψ).1; exact ⟨ψ, P, hψ, hP.trans (congrArg payoff hψ)⟩

private lemma withAnc [Nonempty d] [Nonempty k] (U V : Matrix.unitaryGroup d ℂ) :
    IsGreatest {s : ℝ | ∃ ρ : MState (d × k), ∃ M : POVM Bool (d × k), assisted U V ρ M = s}
      (payoff (delta (rel U V))) := by
  have eq (ρ : MState (d × k))
    (P : POVM Bool (d × k)) : assisted U V ρ P = valNoAnc (liftU U k) (liftU V k) ρ P := by
    unfold assisted; rw [lift_channel, lift_channel]; rfl
  refine ⟨?_, ?_⟩
  · obtain ⟨ψ, _, hψ, _⟩ := noanc_witness U V; let χ := Ket.basis (Classical.arbitrary k)
    let ξ := ψ.prod χ
    have hprod : MState.pure ξ = (MState.pure ψ).prod (MState.pure χ) := MState.pure_prod_pure ψ χ
    obtain ⟨D, hD⟩ := (orbit (liftU U k) (liftU V k) ξ).1
    refine ⟨MState.pure ξ, D, (eq _ _).trans (hD.trans ?_)⟩
    rw [lift_rel, tr_reduce, hprod, MState.traceRight_prod_eq, hψ]
  · rintro _ ⟨ρ, P, rfl⟩; rw [eq]; exact mixed_bound ..

private lemma perfect [Nonempty d] (U V : Matrix.unitaryGroup d ℂ) :
    payoff (delta (rel U V)) = 1 ↔ (0 : ℂ) ∈ hull (rel U V) := by
  let W := rel U V
  have hc := (geometry W).2.2.isClosed
  have hne := Set.nonempty_of_mem ((geometry W).1 (MState.uniform : MState d))
  rw [hc.mem_iff_infDist_zero hne]; change payoff (delta W) = 1 ↔ delta W = 0
  constructor
  · intro h; unfold payoff at h
    have he : √(1 - (delta W)^2) = 1 := by linarith
    have hg : 0 ≤ 1-(delta W)^2 := by
      by_contra! hc; rw [Real.sqrt_eq_zero_of_nonpos hc.le] at he; norm_num at he
    nlinarith [Real.sq_sqrt hg]
  · rintro h; rw [h]; norm_num [payoff]
/-! ## D. The attained overlap and discrimination optima -/

/-- **Spectral-hull distance for two unitary channels.** This is the distance from zero to the
real convex hull in the complex plane of the spectrum of $U^*V$. The unitaries need not have
determinant one. The distance is not the half-angle of a containing arc.

Source: A. Acín, *Statistical distinguishability between unitary operations*, Physical Review
Letters 87 (2001), 177901, [DOI](https://doi.org/10.1103/PhysRevLett.87.177901), read in
[arXiv:quant-ph/0102064v2, §III, (28)–(29), p. 5](https://arxiv.org/pdf/quant-ph/0102064v2#page=5).
Acín uses convex combinations of the relative eigenvalues and expresses the minimum squared
modulus in terms of their containing arc. For a nonempty system, $\delta$ is the least modulus
of a point in the hull, not the half-angle of the containing arc. For an empty system the hull
is empty and the distance is defined to be zero. -/
def spectralDistance (U V : Matrix.unitaryGroup d ℂ) : ℝ :=
  Metric.infDist (0 : ℂ) (convexHull ℝ (spectrum ℂ (U.valᴴ * V.val)))

/-- **Minimum one-shot overlap for unitary discrimination.** On a nonempty finite system,
the least $|\langle\psi,U^*V\psi\rangle|$ over unit kets is the distance from zero to the convex
hull of the spectrum of $U^*V$. In particular the infimum is attained, including when it is zero.

Source: A. Acín, *Statistical distinguishability between unitary operations*, Physical Review
Letters 87 (2001), 177901, [DOI](https://doi.org/10.1103/PhysRevLett.87.177901), read in
[arXiv:quant-ph/0102064v2, §III, (28)–(29), p. 5](https://arxiv.org/pdf/quant-ph/0102064v2#page=5)
for the convex-eigenvalue minimization and attainment without entanglement in $SU(d)$. The
formulation for arbitrary finite-dimensional unitaries is proved here. -/
theorem minimum_overlap [Nonempty d] (U V : Matrix.unitaryGroup d ℂ) :
    IsLeast (Set.range fun ψ : Ket d ↦
      ‖star (ψ : d → ℂ) ⬝ᵥ ((U.valᴴ * V.val) *ᵥ (ψ : d → ℂ))‖) (spectralDistance U V) := by
  have h := least (rel U V)
  simp_rw [dotTrace] at h
  exact h

/-- **Optimal one-shot success for equally likely unitary channels.** Let $\delta$ be the distance
from zero to the convex hull of the spectrum of $U^*V$. For every nonempty finite reference and
system, the greatest success probability over all joint density inputs and all binary POVMs on
the joint output is $(1+\sqrt{1-\delta^2})/2$. The reference is untouched. A pure input with
relative overlap $\delta$ and a binary POVM on the system alone already attain this probability.
The optimum is one exactly when the convex hull contains zero.

Source: A. Acín, *Statistical distinguishability between unitary operations*, Physical Review
Letters 87 (2001), 177901, [DOI](https://doi.org/10.1103/PhysRevLett.87.177901), read in
[arXiv:quant-ph/0102064v2, §II.A, (13)–(17), p. 3](https://arxiv.org/pdf/quant-ph/0102064v2#page=3)
and [§III, (28)–(29), p. 5](https://arxiv.org/pdf/quant-ph/0102064v2#page=5). Acín minimizes
the squared output overlap for special unitaries and states that an unentangled input suffices.
The equal-prior binary success maximum for general unitaries, joint mixed inputs and arbitrary
finite references is proved here. -/
theorem optimal_success [Nonempty d] [Nonempty k] (U V : Matrix.unitaryGroup d ℂ) :
    let δ := spectralDistance U V
    let p := (1 + √(1 - δ ^ 2)) / 2
    IsGreatest {s : ℝ | ∃ ρ : MState (d × k), ∃ B : POVM Bool (d × k),
      equalPriorSuccess (((CPTPMap.ofUnitary U).prod (CPTPMap.id (dIn := k))) ρ)
        (((CPTPMap.ofUnitary V).prod (CPTPMap.id (dIn := k))) ρ) B = s} p ∧
    (∃ ψ : Ket d, ∃ B : POVM Bool d,
      ‖star (ψ : d → ℂ) ⬝ᵥ ((U.valᴴ * V.val) *ᵥ (ψ : d → ℂ))‖ = δ ∧
      equalPriorSuccess (CPTPMap.ofUnitary U (MState.pure ψ))
        (CPTPMap.ofUnitary V (MState.pure ψ)) B = p) ∧
    (p = 1 ↔ (0 : ℂ) ∈ convexHull ℝ (spectrum ℂ (U.valᴴ * V.val))) := by
  refine ⟨withAnc (k := k) U V, ?_, perfect U V⟩
  obtain ⟨ψ, B, hψ, hB⟩ := noanc_witness U V
  rw [dotTrace] at hψ
  exact ⟨ψ, B, hψ, hB⟩

end UnitaryDiscrimination
