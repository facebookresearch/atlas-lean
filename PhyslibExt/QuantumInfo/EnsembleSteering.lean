/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.Channels
public import QuantumInfo.States.Ensemble
import QuantumInfo.Entropy.Relative
import Mathlib.Tactic.NormNum

/-!
# Steering a pure-state ensemble by measuring an arbitrary purification

A measurement on the ancillary system realizes each member of a prescribed decomposition of the
system marginal, with its original probability.

## i. Overview

The purification and both finite spaces are fixed. Only the ancillary POVM is chosen. No inverse
of an invertible density matrix or enlargement of the ancillary space is required.

## ii. Key results

`PEnsemble.exists_steering_POVM` identifies each unnormalized conditional state, including those
for labels of zero probability.

## iii. Table of contents

* A. Lifting effects through a purification
* B. Conditional states of an ancillary measurement
* C. Realizing the ensemble

## iv. References

K. A. Kirkpatrick, *The Schrödinger–HJW Theorem*, Foundations of Physics Letters 19 (2006),
no. 1, 95–102, [DOI](https://doi.org/10.1007/s10702-006-1852-1), read in
arXiv:quant-ph/0305068v3, §3, Theorem (a), p. 2 and §4, p. 4.
-/

@[expose] public section

open Matrix HermitianMat
open scoped Matrix Kronecker ComplexOrder
noncomputable section
namespace PEnsemble

/-! ## A. Lifting effects through a purification -/

variable {d b ι : Type*} [Fintype d] [Fintype b] [Fintype ι] [DecidableEq d] [DecidableEq b]
private abbrev HM (d : Type*) := HermitianMat d ℂ
private abbrev coeff (ψ : Ket (d × b)) : Matrix d b ℂ := Matrix.of (fun x j ↦ ψ (x, j))
private lemma marginal (ψ : Ket (d × b)) : (MState.pure ψ).traceRight.m = coeff ψ * (coeff ψ)ᴴ := by
  ext x y; change (∑ j : b, (MState.pure ψ).m (x, j) (y, j)) = _
  simp [MState.pure_apply, coeff, Matrix.mul_apply, conjTranspose_apply]

private def transH (V : HM b) : HM b := ⟨V.matᵀ, V.H.transpose⟩

private def transposePOVM (F : ι → HM b) (hf : ∀ i, 0 ≤ F i) (hn : ∑ i, F i = 1) :
    POVM ι b where
  mats := fun i ↦ transH (F i)
  nonneg := fun i ↦ HermitianMat.zero_le_iff.mpr
    (Matrix.posSemidef_transpose_iff.mpr (HermitianMat.zero_le_iff.mp (hf i)))
  normalized := by
    apply Subtype.ext
    change HermitianMat.mat (∑ i, transH (F i)) = 1
    rw [mat_finset_sum]
    change (∑ i, (F i).matᵀ) = 1
    rw [← Matrix.transpose_sum, ← mat_finset_sum, hn, mat_one, Matrix.transpose_one]

omit [Fintype d] in
private lemma lift_effects [Finite d] (p : ProbDistribution ι) (A : ι → HM d) (R : HM d)
    (hA : ∀ i, 0 ≤ A i) (hs : ∑ i, A i = R) (X : Matrix d b ℂ) (hX : X * Xᴴ = R.mat) :
    ∃ M : POVM ι b, ∀ i, X * (M.mats i).matᵀ * Xᴴ = (A i).mat := by
  classical
  let := Fintype.ofFinite d
  have hR : 0 ≤ R := hs ▸ Finset.sum_nonneg (fun i _ ↦ hA i)
  let Z := (R ^ (-1 : ℝ)).mat
  let H := Xᴴ * Z
  have zsa : Zᴴ = Z := conjTranspose_mat _
  have hZRZ : Z * R.mat * Z = Z := by
    have h := conj_rpow (A := R) (r := (1 : ℝ)) (q := (-1 : ℝ)) hR (by norm_num) (by norm_num)
    rw [rpow_one, show (1 : ℝ) + 2 * (-1) = -1 by norm_num] at h
    simpa only [conj_apply_mat, conjTranspose_mat] using congrArg HermitianMat.mat h
  have hP : X * H = R.supportProj.mat := by
    dsimp only [H]; rw [← Matrix.mul_assoc, hX]
    have h := rpow_neg_mul_rpow_eq_supportProj (A := R) hR (p := (-1 : ℝ)) (by norm_num)
    rw [neg_neg, rpow_one] at h; exact h
  have transport (D : HM d) (hk : R.ker ≤ D.ker) : X * (D.conj H).mat * Xᴴ = D.mat := by
    have hright := mul_supportProj_of_ker_le (A := D) (B := R) hk
    have hleft := congrArg Matrix.conjTranspose hright
    simp only [Matrix.conjTranspose_mul, conjTranspose_mat] at hleft
    calc
      _ = (X * H) * D.mat * (X * H)ᴴ := by
        simp only [conj_apply_mat, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = D.mat := by rw [hP, conjTranspose_mat, hleft, hright]
  let Q := R.conj H
  have hQ : Q.mat = Xᴴ * Z * X := by
    calc
      _ = Xᴴ * (Z * R.mat * Z) * X := by
        simp [Q, H, Matrix.conjTranspose_mul, zsa, Matrix.mul_assoc]
      _ = _ := by rw [hZRZ]
  have idem : Q.mat * Q.mat = Q.mat := by
    rw [hQ]
    calc
      _ = Xᴴ * (Z * (X * Xᴴ) * Z) * X := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hX, hZRZ]
  have kres : 0 ≤ (1 - Q : HM b) := by
    apply HermitianMat.zero_le_iff.mpr
    have h := Matrix.posSemidef_self_mul_conjTranspose (1 - Q.mat)
    simpa only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, conjTranspose_mat, sub_mul,
      mul_sub, one_mul, mul_one, idem, sub_self, sub_zero, mat_sub, mat_one] using h
  have hzero : X * (1-Q).mat * Xᴴ = 0 := by
    rw [mat_sub, mat_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hX,
      show X * Q.mat * Xᴴ = R.mat from transport R le_rfl, sub_self]
  let F (i : ι) := (A i).conj H + (p i : ℝ) • (1-Q)
  have hf (i : ι) : 0 ≤ F i := add_nonneg (conj_nonneg _ (hA i)) (smul_nonneg Prob.zero_le_coe kres)
  have hn : ∑ i, F i = 1 := by
    simp only [F, Finset.sum_add_distrib, ← map_sum, hs, ← Finset.sum_smul, p.normalized, one_smul]
    abel
  let M := transposePOVM F hf hn
  refine ⟨M, fun i ↦ ?_⟩
  change X * (F i).matᵀᵀ * Xᴴ = _
  have hk := ker_antitone (hA i) (show A i ≤ R from
    hs ▸ Finset.single_le_sum (fun j _ ↦ hA j) (Finset.mem_univ i))
  simp only [transpose_transpose, F, mat_add, mat_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, transport _ hk, hzero, smul_zero, add_zero]

omit [DecidableEq b] in
private lemma apply_local (ψ : Ket (d × b)) (K : Matrix b b ℂ) (a : d) (j : b) :
    (((1 : Matrix d d ℂ) ⊗ₖ K) *ᵥ (ψ : d × b → ℂ)) (a, j) = (coeff ψ * Kᵀ) a j := by
  classical
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply,
    Matrix.mul_apply, coeff, mul_comm, ite_mul, mul_ite]

/-! ## B. Conditional states of an ancillary measurement -/

/-- **Unnormalized state after an ancillary measurement outcome.** For a joint state $τ$ of
systems $A, B$ and a POVM on $B$, let $M_i$ be the effect for label $i$. Apply the local filter
$I_A\otimes M_i^{1/2}$ on both sides of $τ$ and trace out $B$. The trace of the result is the
outcome probability; no division by this probability is used.

Source: K. A. Kirkpatrick, *The Schrödinger–HJW Theorem*, Foundations of Physics Letters 19 (2006),
no. 1, 95–102, [DOI](https://doi.org/10.1007/s10702-006-1852-1), read in
[arXiv:quant-ph/0305068v3, §3(a), p. 2](https://arxiv.org/pdf/quant-ph/0305068v3#page=2),
uses an orthonormal ancillary family. The square-root filter here specifies the measurement
operation for general POVMs, not a definition taken from that paper. -/
noncomputable def _root_.POVM.ancillaOutcomeState (M : POVM ι b) (i : ι) (τ : MState (d × b)) :
    HermitianMat d ℂ :=
  (τ.M.conj ((1 : Matrix d d ℂ) ⊗ₖ ((M.mats i) ^ (1/2 : ℝ)).mat)).traceRight

private lemma arm_pure (M : POVM ι b) (i : ι) (ψ : Ket (d × b)) :
    (M.ancillaOutcomeState i (MState.pure ψ)).mat = coeff ψ * (M.mats i).matᵀ * (coeff ψ)ᴴ := by
  let K := ((M.mats i) ^ (1/2 : ℝ)).mat
  let L := (1 : Matrix d d ℂ) ⊗ₖ K
  let f := (ψ : d × b → ℂ)
  have hp : (MState.pure ψ).m = vecMulVec f (star f) := by ext a c; rfl
  have h : L * (MState.pure ψ).m * Lᴴ = vecMulVec (L *ᵥ f) (star (L *ᵥ f)) := by
    rw [hp, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]
  have hs : Kᴴ = K := HermitianMat.conjTranspose_mat _
  have hs2 : K * K = (M.mats i).mat := pow_half_mul (M.nonneg i)
  change (L * (MState.pure ψ).m * Lᴴ).traceRight = _
  rw [h]
  calc
    _ = (coeff ψ * Kᵀ) * (coeff ψ * Kᵀ)ᴴ := by
      ext a c
      change (∑ j : b, (L *ᵥ f) (a, j) * star ((L *ᵥ f) (c, j))) = _
      simp only [L, f, apply_local, Matrix.mul_apply (M := coeff ψ * Kᵀ), conjTranspose_apply]
    _ = _ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, hs,
        Matrix.mul_assoc, ← Matrix.mul_assoc Kᵀ Kᵀ, ← Matrix.transpose_mul, hs2, Matrix.mul_assoc]

/-! ## C. Realizing the ensemble -/

/-- **Schrödinger–HJW steering for a fixed purification.** Let $ρ$ be the average of a finite
ensemble of pure states $|ψ_i\rangle$ with probabilities $p_i$. For any fixed pure bipartite state
whose system marginal is $ρ$, there is a POVM on its ancillary space such that the unnormalized
system state for each outcome $i$ is $p_i |ψ_i\rangle\langle ψ_i|$. Thus the outcome has probability
$p_i$, and for $p_i>0$ its conditional state is the prescribed pure state.

Source: K. A. Kirkpatrick, *The Schrödinger–HJW Theorem*, Foundations of Physics Letters 19 (2006),
no. 1, 95–102, [DOI](https://doi.org/10.1007/s10702-006-1852-1), read in
[arXiv:quant-ph/0305068v3, §3(a), p. 2](https://arxiv.org/pdf/quant-ph/0305068v3#page=2).
Kirkpatrick gives an orthonormal ancillary family for a positive-weight, noncollinear ensemble
when its size is at most the ancillary dimension. The POVM version with any finite number of
labels, allowing repeated states and zero weights on the original ancilla, is proved here. In
[§4, p. 4](https://arxiv.org/pdf/quant-ph/0305068v3#page=4), Kirkpatrick credits Schrödinger
(1936) with part (a) and identifies it with the application in §3.3 of Hughston, Jozsa and
Wootters; neither original was consulted here. -/
theorem exists_steering_POVM (e : PEnsemble d ι) (ρ : MState d) (ψ : Ket (d × b))
    (he : Ensemble.mix (Ensemble.toMEnsemble e) = ρ) (hψ : (MState.pure ψ).traceRight = ρ) :
    ∃ M : POVM ι b, ∀ i,
      M.ancillaOutcomeState i (MState.pure ψ) = (e.distr i : ℝ) • (MState.pure (e.states i)).M := by
  let A (i : ι) := (e.distr i : ℝ) • (MState.pure (e.states i)).M
  have hA (i : ι) : 0 ≤ A i := smul_nonneg Prob.zero_le_coe (MState.pure (e.states i)).nonneg
  have hsum : ∑ i, A i = ρ.M := by rw [← he]; rfl
  have hx : coeff ψ * (coeff ψ)ᴴ = ρ.M.mat := by rw [← marginal, hψ]; rfl
  obtain ⟨M, hM⟩ := lift_effects e.distr A ρ.M hA hsum (coeff ψ) hx
  refine ⟨M, fun i ↦ ?_⟩; apply Subtype.ext
  change (M.ancillaOutcomeState i (MState.pure ψ)).mat = (A i).mat
  rw [arm_pure, hM]
end PEnsemble
