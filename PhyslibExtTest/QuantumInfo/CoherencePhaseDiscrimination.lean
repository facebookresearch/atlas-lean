/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.CoherencePhaseDiscrimination

noncomputable section
open Matrix PhyslibExt.QuantumInfo.CoherencePhaseDiscrimination
open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace
namespace PhyslibExtTest.QuantumInfo.CoherencePhaseDiscrimination

/-- Projector onto the uniform qutrit ket. -/
private abbrev P : Matrix (Fin 3) (Fin 3) ℂ := of fun _ _ ↦ 1 / 3
private lemma pp : P * P = P := by ext i j; norm_num [P, Matrix.mul_apply, Fin.sum_univ_succ]
private lemma ph : Pᴴ = P := by ext i j; norm_num [P, conjTranspose_apply, map_ofNat]
private lemma pt : P.trace = 1 := by norm_num [P, Matrix.trace, Fin.sum_univ_succ]
/-- Complement of the uniform projector. -/
private abbrev Q := 1 - P
private lemma qq : Q * Q = Q := by simp [Q, Matrix.sub_mul, Matrix.mul_sub, pp]
private lemma qp : Q.PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self Q; rwa [show Qᴴ = Q by simp [Q, ph], qq] at h
private lemma qt : Q.trace = 2 := by norm_num [Q, Matrix.trace_sub, pt]
/-- Normalized state on the two-dimensional complement. -/
private def ρ : MState (Fin 3) :=
  ⟨⟨(1 / 2 : ℝ) • Q, (qp.smul (show 0 ≤ (1 / 2 : ℝ) by norm_num)).1⟩,
  HermitianMat.zero_le_iff.mpr (qp.smul (show 0 ≤ (1 / 2 : ℝ) by norm_num)), by
    change (((1 / 2 : ℝ) • Q).trace).re = 1; rw [Matrix.trace_smul, qt]
    norm_num [Complex.real_smul]⟩
/-- Pure noise that cancels the negative off-diagonal entries. -/
private def τ : MState (Fin 3) :=
  have hp : P.PosSemidef := by have h := posSemidef_conjTranspose_mul_self P; rwa [ph, pp] at h
  ⟨⟨P, hp.1⟩, HermitianMat.zero_le_iff.mpr hp, by change P.trace.re = 1; rw [pt]; rfl⟩
private lemma uniform_mat : (MState.uniform : MState (Fin 3)).m = (1 / 3 : ℝ) • 1 := by
  ext i j; change diagonal (fun k : Fin 3 ↦ ((ProbDistribution.uniform k : ℝ) : ℂ)) i j = _
  by_cases e : i = j <;> norm_num [Matrix.diagonal_apply, Matrix.one_apply,
    ProbDistribution.uniform_def, Complex.real_smul, e]
private lemma half_feasible : (1 / 2 : ℝ) ∈ noiseWeights ρ := by
  refine ⟨by norm_num, τ, MState.uniform, ?_, ?_⟩
  · intro i j h; rw [uniform_mat]; simp [h]
  · apply HermitianMat.ext; rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_smul]
    change (1 / 2 : ℝ) • Q + (1 / 2 : ℝ) • P = (1 + 1 / 2 : ℝ) • (MState.uniform : MState (Fin 3)).m
    rw [uniform_mat]
    rw [← smul_add, sub_add_cancel, smul_smul]; norm_num
private lemma half_min : robustness ρ = 1 / 2 := by
  let X : HermitianMat (Fin 3) ℂ := (3 / 2 : ℝ) • ⟨Q, qp.1⟩
  have hp : 0 ≤ X := smul_nonneg (by norm_num) (HermitianMat.zero_le_iff.mpr qp)
  -- The positive witness has unit diagonal and pairs with the probe to 3/2.
  have val : inner ℝ X ρ.M = 3 / 2 := by
    rw [HermitianMat.inner_eq_re_trace]
    change ((((3 / 2 : ℝ) • Q) * ((1 / 2 : ℝ) • Q)).trace).re = _
    rw [Matrix.smul_mul, Matrix.mul_smul, qq, trace_smul, trace_smul, qt]
    norm_num [Complex.real_smul]
  have hleast := (optimal_phase_advantage ρ).1
  refine le_antisymm (hleast.2 half_feasible) ?_
  obtain ⟨hs, η, δ, hd, he⟩ := hleast.1
  have dg : δ.m = diagonal δ.m.diag := by ext i j; by_cases e : i = j <;> simp [e, hd]
  have diag1 (i : Fin 3) : X i i = 1 := by
    change ((3 / 2 : ℝ) • Q) i i = 1; norm_num [Q, P, Complex.real_smul]
  have hδ : inner ℝ X δ.M = 1 := by
    rw [HermitianMat.inner_eq_re_trace]; change (X.mat * δ.m).trace.re = 1
    have tr : (X.mat * δ.m).trace = δ.m.trace := by
      conv_lhs => rw [dg]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
      apply Finset.sum_congr rfl; intro i _
      change X i i * δ.m i i = _; rw [diag1, one_mul]
    rw [tr, δ.tr']; rfl
  have z := congrArg (inner ℝ X) he
  simp only [inner_add_right, real_inner_smul_right, val, hδ, mul_one] at z
  linarith [mul_nonneg hs (HermitianMat.inner_ge_zero hp η.nonneg)]

-- This mixed qutrit has robustness 1/2 (not its l1-coherence, which is 1).
-- Its best probability for the uniform three-phase game is 1/2 versus 1/3 for incoherent probes.
example : IsGreatest (advantages ρ) (3 / 2) ∧
    bestSuccess ProbDistribution.uniform (clockPhases (d := 3)) ρ = 1 / 2 := by
  obtain ⟨_, adv, M, _, v⟩ := optimal_phase_advantage ρ
  rw [half_min] at adv v; norm_num at adv v; exact ⟨adv, v⟩

-- Duplicate phases and skewed priors do not falsely give an incoherent probe an advantage.
example (z : Circle) :
    let p := ProbDistribution.mk' ![1 / 5, 4 / 5]
      (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two]);
    bestSuccess p (fun _ ↦ z) (MState.uniform : MState (Fin 3)) = 4 / 5 := by
  intro p; rw [diagonal_bestSuccess]; swap
  · intro i j h; rw [uniform_mat]; simp [h]
  apply le_antisymm (Finset.sup'_le _ _ (by
    intro i _; fin_cases i <;> norm_num [p, ProbDistribution.mk']))
  exact Finset.le_sup' (fun k ↦ (p k : ℝ)) (Finset.mem_univ (1 : Fin 2))

end PhyslibExtTest.QuantumInfo.CoherencePhaseDiscrimination
