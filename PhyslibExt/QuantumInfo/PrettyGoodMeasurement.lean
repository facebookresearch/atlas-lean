/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.Channels
import QuantumInfo.Entropy.Relative
public import QuantumInfo.States.Ensemble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The pretty-good measurement for pure-state discrimination

The square-root measurement distinguishes a finite ensemble of complex pure states with success
probability at least the square of the optimal discrimination probability.

## i. Overview

The average state may be singular. The inverse square root acts only on its support; on its
kernel each outcome receives its prior share of the identity, giving a POVM on the whole space.

## ii. Key results

`PEnsemble.barnum_knill` gives an attaining optimal POVM and bounds its success probability
in terms of `PEnsemble.prettyGoodMeasurement`.

## iii. Table of contents

* A. Estimates on the support of an average state
* B. The measurement and its success probability
* C. The Barnum–Knill bound

## iv. References

A. Montanaro, *On the distinguishability of random quantum states*, Communications in
Mathematical Physics 273 (2007), 619–636, https://doi.org/10.1007/s00220-007-0221-7. Read in
arXiv:quant-ph/0607011v2, §2, pp. 2–3, Theorem 2.1 and Appendix A, p. 15. Montanaro credits
Theorem 2.1 to Barnum and Knill [3]; that work was not consulted here.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix
open HermitianMat
noncomputable section
namespace PEnsemble

/-! ## A. Estimates on the support of an average state -/

variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
private abbrev H (d : Type*) := HermitianMat d ℂ

omit [DecidableEq d] in
private lemma move (X Y D : H d) :
    ⟪X.conj D.mat, Y⟫_ℝ = ⟪X, Y.conj D.mat⟫_ℝ := by
  simp only [inner_eq_re_trace, conj_apply_mat, conjTranspose_mat]
  congr 1
  calc
    (D.mat * X.mat * D.mat * Y.mat).trace =
        (D.mat * (X.mat * D.mat * Y.mat)).trace := by simp only [Matrix.mul_assoc]
    _ = ((X.mat * D.mat * Y.mat) * D.mat).trace := Matrix.trace_mul_comm ..
    _ = _ := by simp only [Matrix.mul_assoc]

private lemma absorb {A R : H d} (h : R.ker ≤ A.ker) : A.conj R.supportProj.mat = A := by
  have hR := HermitianMat.mul_supportProj_of_ker_le (A := A) (B := R) h
  have hL := congrArg Matrix.conjTranspose hR
  simp only [Matrix.conjTranspose_mul, conjTranspose_mat] at hL
  apply Subtype.ext
  change R.supportProj.mat * A.mat * R.supportProj.matᴴ = A.mat
  rw [conjTranspose_mat, hL, hR]

omit [DecidableEq d] in
private lemma gram (X D : H d) : ‖X.conj D.mat‖ ^ 2 = ⟪X, X.conj (D.mat * D.mat)⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, move, conj_conj]

private lemma sum_raw_effects {A : ι → H d} {R : H d} (hR : 0 ≤ R) (hs : ∑ i, A i = R) :
    ∑ i, (A i).conj (R ^ (-1/2 : ℝ)).mat = R.supportProj := by
  rw [← map_sum, hs]
  apply Subtype.ext
  change (R.conj (R ^ (-1/2 : ℝ)).mat).mat = R.supportProj.mat
  rw [conj_apply_mat, conjTranspose_mat]
  have h₁ : (R ^ (-1/2 : ℝ)).mat * R.mat = (R ^ (1/2 : ℝ)).mat := by
    have e := mat_rpow_add hR (p := -1/2) (q := 1) (by norm_num)
    rw [show (-1/2 : ℝ) + 1 = 1/2 by norm_num, rpow_one] at e
    exact e.symm
  rw [h₁]
  convert rpow_neg_mul_rpow_eq_supportProj hR (p := (-1/2 : ℝ)) (by norm_num) using 1; norm_num

private lemma scaled_inner {A R : H d} (B : H d) (hR : 0 ≤ R) (hk : R.ker ≤ A.ker) :
    ⟪A.conj (R ^ (-1/4 : ℝ)).mat, B.conj (R ^ (1/4 : ℝ)).mat⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [← move, conj_conj]
  have h : (R ^ (1/4 : ℝ)).mat * (R ^ (-1/4 : ℝ)).mat = R.supportProj.mat := by
    convert rpow_neg_mul_rpow_eq_supportProj hR (p := (-1/4 : ℝ)) (by norm_num) using 1; norm_num
  rw [h, absorb hk]

private lemma square_le_raw_success (A : ι → H d) (R : H d) (hA : ∀ i, 0 ≤ A i)
    (hs : ∑ i, A i = R) (ht : R.trace = 1) (M : POVM ι d) :
    (∑ i, ⟪A i, M.mats i⟫_ℝ)^2 ≤ ∑ i, ⟪A i, (A i).conj (R ^ (-1/2 : ℝ)).mat⟫_ℝ := by
  classical
  have hR : 0 ≤ R := hs ▸ Finset.sum_nonneg (fun i _ ↦ hA i)
  let X i := (A i).conj (R ^ (-1/4 : ℝ)).mat
  let Y i := (M.mats i).conj (R ^ (1/4 : ℝ)).mat
  have hB (i : ι) : M.mats i ≤ 1 :=
    M.normalized ▸ Finset.single_le_sum (fun j _ ↦ M.nonneg j) (Finset.mem_univ i)
  have hk (i : ι) : R.ker ≤ (A i).ker := ker_antitone (hA i)
    (hs ▸ Finset.single_le_sum (fun j _ ↦ hA j) (Finset.mem_univ i))
  have h₁ (i : ι) : ‖X i‖^2 = ⟪A i, (A i).conj (R ^ (-1/2 : ℝ)).mat⟫_ℝ := by
    dsimp only [X]
    rw [gram, ← mat_rpow_add hR (by norm_num : (-1/4 : ℝ) + -1/4 ≠ 0)]
    norm_num
  have h₂ (i : ι) : ‖Y i‖^2 ≤ ⟪R, M.mats i⟫_ℝ := by
    dsimp only [Y]
    rw [gram, ← mat_rpow_add hR (by norm_num : (1/4 : ℝ) + 1/4 ≠ 0)]
    norm_num
    let D := R ^ (1/2 : ℝ)
    calc
      ⟪M.mats i, (M.mats i).conj D.mat⟫_ℝ ≤ ⟪(1 : H d), (M.mats i).conj D.mat⟫_ℝ :=
        inner_mono' (conj_nonneg D.mat (M.nonneg i)) (hB i)
      _ = ⟪(1 : H d).conj D.mat, M.mats i⟫_ℝ := (move ..).symm
      _ = _ := by
        congr 1
        apply Subtype.ext
        change D.mat * 1 * D.matᴴ = R.mat
        rw [mul_one, conjTranspose_mat]; exact pow_half_mul hR
  have hsum : (∑ i, ‖Y i‖^2) ≤ 1 := calc
    _ ≤ ∑ i, ⟪R, M.mats i⟫_ℝ := Finset.sum_le_sum (fun i _ ↦ h₂ i)
    _ = 1 := by rw [← inner_sum, M.normalized, inner_one, ht]
  have hab : ∑ i, ⟪A i, M.mats i⟫_ℝ ≤ ∑ i, ‖X i‖ * ‖Y i‖ := by
    apply Finset.sum_le_sum; intro i _
    rw [← scaled_inner (M.mats i) hR (hk i)]; exact real_inner_le_norm ..
  calc
    _ ≤ (∑ i, ‖X i‖ * ‖Y i‖)^2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ inner_ge_zero (hA i) (M.nonneg i)) hab 2
    _ ≤ (∑ i, ‖X i‖^2) * ∑ i, ‖Y i‖^2 := Finset.sum_mul_sq_le_sq_mul_sq ..
    _ ≤ (∑ i, ‖X i‖^2) * 1 :=
      mul_le_mul_of_nonneg_left hsum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = _ := by simp only [h₁, mul_one]

/-! ## B. The measurement and its success probability -/

private abbrev wt (e : PEnsemble d ι) (i : ι) : H d :=
  (e.distr i : ℝ) • (MState.pure (e.states i)).M
private abbrev avg (e : PEnsemble d ι) := (Ensemble.mix (Ensemble.toMEnsemble e)).M

private lemma wt_nonneg (e : PEnsemble d ι) (i : ι) : 0 ≤ wt e i :=
  smul_nonneg Prob.zero_le_coe (MState.pure (e.states i)).nonneg

private lemma wt_sum (e : PEnsemble d ι) : ∑ i, wt e i = avg e := rfl

/-- **The pretty-good measurement of a pure-state ensemble.**
For unit vectors $\psi_i$ with prior probabilities $p_i$, let $A_i=p_i|\psi_i\rangle\langle\psi_i|$
and $\rho=\sum_i A_i$. Let $K$ be the orthogonal projection onto $\ker\rho$.
Outcome $i$ has effect $\rho^{-1/2}A_i\rho^{-1/2}+p_iK$, where the inverse square root is zero
on the kernel. The added effects complete the measurement on the ambient space; they contribute
nothing to the discrimination probability.

Source: A. Montanaro, *On the distinguishability of random quantum states*, Communications in
Mathematical Physics 273 (2007), 619–636, https://doi.org/10.1007/s00220-007-0221-7, read in
[arXiv:quant-ph/0607011v2, §2.1, p. 3](https://arxiv.org/pdf/quant-ph/0607011v2#page=3).
Montanaro gives the measurement on the support and cites Hausladen et al. [9] and
Hausladen–Wootters [10] among earlier independent identifications (not consulted here).
The prior-weighted completion on the kernel is chosen here. -/
noncomputable def prettyGoodMeasurement (e : PEnsemble d ι) : POVM ι d where
  mats i :=
    let ρ := (Ensemble.mix (Ensemble.toMEnsemble e)).M
    let A := (e.distr i : ℝ) • (MState.pure (e.states i)).M
    A.conj (ρ ^ (-1/2 : ℝ)).mat + (e.distr i : ℝ) • ρ.kerProj
  nonneg i := by
    refine add_nonneg (conj_nonneg _ ?_) ?_
    · exact smul_nonneg Prob.zero_le_coe (MState.pure (e.states i)).nonneg
    · exact smul_nonneg Prob.zero_le_coe (projector_nonneg _)
  normalized := by
    rw [Finset.sum_add_distrib,
      sum_raw_effects (Ensemble.mix (Ensemble.toMEnsemble e)).nonneg (wt_sum e),
      ← Finset.sum_smul, e.distr.normalized, one_smul, add_comm, kerProj_add_supportProj]

/-- **Average success probability for pure-state discrimination.** If state $i$ is drawn
with probability $p_i$, success means that measuring it reports outcome $i$.

Source: A. Montanaro, *On the distinguishability of random quantum states*, Communications in
Mathematical Physics 273 (2007), 619–636, https://doi.org/10.1007/s00220-007-0221-7, read in
[arXiv:quant-ph/0607011v2, (1), p. 2](https://arxiv.org/pdf/quant-ph/0607011v2#page=2). -/
noncomputable def discriminationSuccess (e : PEnsemble d ι) (M : POVM ι d) : ℝ :=
  ∑ i, (e.distr i : ℝ) * (M.measure (MState.pure (e.states i)) i : ℝ)

private lemma success_eq_sum (e : PEnsemble d ι) (M : POVM ι d) :
    discriminationSuccess e M = ∑ i, ⟪wt e i, M.mats i⟫_ℝ := by
  apply Finset.sum_congr rfl; intro i _
  rw [wt, HermitianMat.inner_smul_left, HermitianMat.inner_comm]; rfl

/-! ## C. The Barnum–Knill bound -/

private lemma bound (e : PEnsemble d ι) (M : POVM ι d) :
    discriminationSuccess e M ^ 2 ≤ discriminationSuccess e (prettyGoodMeasurement e) := by
  rw [success_eq_sum, success_eq_sum]
  apply (square_le_raw_success _ (avg e) (wt_nonneg e) (wt_sum e)
    (Ensemble.mix (Ensemble.toMEnsemble e)).tr M).trans_eq
  apply Finset.sum_congr rfl; intro i _
  change _ = ⟪wt e i, _ + (e.distr i : ℝ) • (avg e).kerProj⟫_ℝ
  have hk := ker_antitone (wt_nonneg e i) (show wt e i ≤ avg e from
    wt_sum e ▸ Finset.single_le_sum (fun j _ ↦ wt_nonneg e j) (Finset.mem_univ i))
  have h0 : ⟪wt e i, (avg e).kerProj⟫_ℝ = 0 := by
    apply (inner_zero_iff (wt_nonneg e i) (show 0 ≤ (avg e).kerProj from projector_nonneg _)).2
    rw [kerProj_ker, ← ker_orthogonal_eq_support, ← ker_orthogonal_eq_support]
    exact Submodule.orthogonal_le hk
  rw [HermitianMat.inner_add_right, HermitianMat.inner_smul_right, h0, mul_zero, add_zero]

private lemma attain (e : PEnsemble d ι) :
    ∃ M : POVM ι d, ∀ N, discriminationSuccess e N ≤ discriminationSuccess e M := by
  let C : Set (ι → H d) := Set.pi Set.univ (fun _ ↦ Set.Icc 0 1) ∩ {v | ∑ i, v i = 1}
  let f (v : ι → H d) := ∑ i, ⟪wt e i, v i⟫_ℝ
  have hf : Continuous f := by unfold f; fun_prop
  have hc : IsCompact C :=
    (isCompact_univ_pi (fun _ ↦ isCompact_Icc)).inter_right
      (isClosed_eq (by fun_prop) continuous_const)
  have mem (M : POVM ι d) : M.mats ∈ C := by
    refine ⟨fun i _ ↦ ⟨M.nonneg i, ?_⟩, M.normalized⟩
    rw [← M.normalized]; exact Finset.single_le_sum (fun j _ ↦ M.nonneg j) (Finset.mem_univ i)
  obtain ⟨v, hv, hmax⟩ := hc.exists_isMaxOn ⟨_, mem (prettyGoodMeasurement e)⟩ hf.continuousOn
  let M : POVM ι d := ⟨v, fun i ↦ (hv.1 i (Set.mem_univ _)).1, hv.2⟩
  refine ⟨M, fun N ↦ ?_⟩; rw [success_eq_sum, success_eq_sum]; exact hmax (mem N)

/-- **Barnum–Knill bound for pure-state discrimination.** For any finite ensemble of unit
vectors in a finite-dimensional complex Hilbert space with prior probabilities summing to one,
some POVM attains the optimal average probability of reporting the correct label. The pretty-good
measurement succeeds with probability at least the square of that optimum. The states need not be
linearly independent or span the space, and zero priors are allowed.

Source: A. Montanaro, *On the distinguishability of random quantum states*, Communications in
Mathematical Physics 273 (2007), 619–636, https://doi.org/10.1007/s00220-007-0221-7, read in
[arXiv:quant-ph/0607011v2, Theorem 2.1, p. 3](https://arxiv.org/pdf/quant-ph/0607011v2#page=3),
with a pure-state proof in Appendix A, p. 15. Montanaro attributes the bound to Barnum and Knill
[3], not consulted here. Attainment over all POVMs is proved here. -/
theorem barnum_knill (e : PEnsemble d ι) :
    ∃ M : POVM ι d, IsGreatest (Set.range (discriminationSuccess e)) (discriminationSuccess e M) ∧
      (discriminationSuccess e M) ^ 2 ≤ discriminationSuccess e (prettyGoodMeasurement e) := by
  obtain ⟨M, hm⟩ := attain e
  exact ⟨M, ⟨⟨M, rfl⟩, fun _ ⟨N, hn⟩ ↦ hn ▸ hm N⟩, bound e M⟩
end PEnsemble
