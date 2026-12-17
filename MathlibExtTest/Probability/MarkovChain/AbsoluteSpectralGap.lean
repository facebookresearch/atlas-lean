/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.Probability.MarkovChain.AbsoluteSpectralGap

/-! Weighted Rayleigh quotients and extremal eigenvalues on two-state chains. -/

open Matrix MathlibExt.Probability.AbsoluteSpectralGap ProbabilityTheory

private noncomputable def uniformWeight : Fin 2 → ℝ := ![1 / 2, 1 / 2]
private def signVector : Fin 2 → ℝ := ![1, -1]
private def alternatingKernel : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

private theorem alternatingKernel_apply_sign : alternatingKernel *ᵥ signVector = -signVector := by
  funext i
  fin_cases i <;>
    norm_num [alternatingKernel, signVector, mulVec, dotProduct, Fin.sum_univ_two]

/-- The opposite signs have zero mean but unit weighted squared norm. -/
example : (∑ x, uniformWeight x * signVector x = 0) ∧
    weightedPairing uniformWeight signVector signVector = 1 := by
  rw [weightedPairing_eq_sum]
  norm_num [uniformWeight, signVector, Fin.sum_univ_two]

/-- On the alternating chain, the signed Rayleigh numerator is negative. -/
example : weightedPairing uniformWeight signVector (alternatingKernel *ᵥ signVector) = -1 := by
  rw [alternatingKernel_apply_sign, weightedPairing_eq_sum]
  norm_num [uniformWeight, signVector, Fin.sum_univ_two]

/-- Taking the modulus gives absolute Rayleigh quotient one on the alternating chain. -/
example : absRayleigh uniformWeight alternatingKernel signVector = 1 := by
  rw [absRayleigh_eq, alternatingKernel_apply_sign, weightedPairing_eq_sum, weightedPairing_eq_sum]
  norm_num [uniformWeight, signVector, Fin.sum_univ_two]

/-- The identity transition also has absolute Rayleigh quotient one on this nonzero vector. -/
example : absRayleigh uniformWeight (1 : Matrix (Fin 2) (Fin 2) ℝ) signVector = 1 := by
  rw [absRayleigh_eq, one_mulVec, weightedPairing_eq_sum]
  norm_num [uniformWeight, signVector, Fin.sum_univ_two]

private noncomputable def centeredSign : MeanZeroVector uniformWeight :=
  ⟨signVector, by
    intro h
    have h0 := congrFun h (0 : Fin 2)
    norm_num [signVector] at h0,
    by norm_num [uniformWeight, signVector, Fin.sum_univ_two]⟩

private theorem oppositeCoordinates (f : MeanZeroVector uniformWeight) :
    f.val 1 = -f.val 0 := by
  have h := f.property.2
  simp [uniformWeight, Fin.sum_univ_two] at h
  linarith

private theorem alternating_mulVec (f : MeanZeroVector uniformWeight) :
    alternatingKernel *ᵥ f.val = -f.val := by
  have hf := oppositeCoordinates f
  funext i
  fin_cases i <;>
    simp [alternatingKernel, mulVec, dotProduct, Fin.sum_univ_two, hf]

private theorem centered_self_pos (f : MeanZeroVector uniformWeight) :
    0 < weightedPairing uniformWeight f.val f.val := by
  have hf := oppositeCoordinates f
  have hn : f.val 0 ≠ 0 := by
    intro hz
    apply f.property.1
    funext i
    fin_cases i <;> simp [hf, hz]
  rw [weightedPairing_eq_sum]
  simp [uniformWeight, Fin.sum_univ_two, hf]
  nlinarith [sq_pos_of_ne_zero hn]

private theorem centered_signed (f : MeanZeroVector uniformWeight) :
    weightedPairing uniformWeight f.val (alternatingKernel *ᵥ f.val) =
      -weightedPairing uniformWeight f.val f.val := by
  rw [alternating_mulVec, weightedPairing_eq_sum, weightedPairing_eq_sum]
  simp [Fin.sum_univ_two]

private theorem centered_image_self (f : MeanZeroVector uniformWeight) :
    weightedPairing uniformWeight (alternatingKernel *ᵥ f.val) (alternatingKernel *ᵥ f.val) =
      weightedPairing uniformWeight f.val f.val := by
  rw [alternating_mulVec, weightedPairing_eq_sum, weightedPairing_eq_sum]
  simp [Fin.sum_univ_two]

private theorem range_eq_singleton_of_centered (g : MeanZeroVector uniformWeight → ℝ) (c : ℝ)
    (hg : ∀ f, g f = c) : Set.range g = {c} := by
  ext x
  constructor
  · rintro ⟨f, rfl⟩
    exact Set.mem_singleton_iff.mpr (hg f)
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    exact ⟨centeredSign, (hg centeredSign).trans hx.symm⟩

private theorem alternating_abs : contractionFactor uniformWeight alternatingKernel = 1 := by
  rw [contractionFactor_eq_sSup, range_eq_singleton_of_centered _ 1, csSup_singleton]
  intro f
  rw [absRayleigh_eq, centered_signed, abs_neg, abs_of_pos (centered_self_pos f),
    div_self (centered_self_pos f).ne']

/-- Lazifying the two-state alternating chain gives the uniform transition matrix. -/
example :
    lazyTransition alternatingKernel =
      !![(1 / 2 : ℝ), 1 / 2; 1 / 2, 1 / 2] := by
  rw [lazyTransition_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [alternatingKernel]

private theorem lazy_alternating_mulVec (f : MeanZeroVector uniformWeight) :
    lazyTransition alternatingKernel *ᵥ f.val = 0 := by
  rw [lazyTransition_eq]
  have hf := oppositeCoordinates f
  funext i
  fin_cases i <;>
    norm_num [alternatingKernel, Matrix.smul_mulVec,
      Matrix.add_mulVec, Matrix.one_mulVec, mulVec, dotProduct,
      Fin.sum_univ_two, hf]

/-- The lazy version of the alternating chain has absolute spectral gap one. -/
example : absoluteGap uniformWeight (lazyTransition alternatingKernel) = 1 := by
  have hcontract :
      contractionFactor uniformWeight (lazyTransition alternatingKernel) = 0 := by
    rw [contractionFactor_eq_sSup,
      range_eq_singleton_of_centered _ 0, csSup_singleton]
    intro f
    rw [absRayleigh_eq, lazy_alternating_mulVec, weightedPairing_eq_sum]
    simp
  rw [absoluteGap_eq_one_sub, hcontract, sub_zero]

/-- The alternating chain has signed supremum minus one. -/
example : signedRayleighSup uniformWeight alternatingKernel = -1 := by
  rw [signedRayleighSup_eq_sSup, range_eq_singleton_of_centered _ (-1), csSup_singleton]
  intro f
  rw [centered_signed, neg_div, div_self (centered_self_pos f).ne']

/-- Both absolute contraction factors are one, so the gap is zero and relaxation time infinite. -/
example : contractionFactor uniformWeight alternatingKernel = 1 ∧
    l2ContractionFactor uniformWeight alternatingKernel = 1 ∧
    absoluteGap uniformWeight alternatingKernel = 0 ∧
    relaxationTime uniformWeight alternatingKernel = ⊤ := by
  have hnorm : l2ContractionFactor uniformWeight alternatingKernel = 1 := by
    rw [l2ContractionFactor_eq_sSup, range_eq_singleton_of_centered _ 1, csSup_singleton]
    intro f
    rw [centered_image_self, div_self (centered_self_pos f).ne', Real.sqrt_one]
  have hgap : absoluteGap uniformWeight alternatingKernel = 0 := by
    rw [absoluteGap_eq_one_sub, alternating_abs, sub_self]
  exact ⟨alternating_abs, hnorm, hgap, relaxationTime_eq_top_of_gap_eq_zero hgap⟩

private theorem alternating_stochastic : alternatingKernel ∈ rowStochastic ℝ (Fin 2) := by
  apply mem_rowStochastic_iff_sum.mpr
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [alternatingKernel]
  · intro i
    fin_cases i <;> norm_num [alternatingKernel, Fin.sum_univ_two]

private theorem alternating_reversible : IsDetailedBalance uniformWeight alternatingKernel := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [uniformWeight, alternatingKernel]

/-- The alternating chain, which is not lazy, has nonnegative absolute spectral gap. -/
example : 0 ≤ absoluteGap uniformWeight alternatingKernel :=
  absoluteGap_nonneg (fun i => by fin_cases i <;> norm_num [uniformWeight])
    alternating_stochastic alternating_reversible

/-- The alternating chain attains the maximum modulus at its negative eigenvalue. -/
example : l2ContractionFactor uniformWeight alternatingKernel = 1 ∧
    IsGreatest {a : ℝ | ∃ r : ℝ, a = |r| ∧
      ∃ f : MeanZeroVector uniformWeight, alternatingKernel *ᵥ f.val = r • f.val} 1 ∧
    absoluteGap uniformWeight alternatingKernel ∈ Set.Icc 0 1 := by
  have hpos (i : Fin 2) : 0 < uniformWeight i := by
    fin_cases i <;> norm_num [uniformWeight]
  have hsum : ∑ i, uniformWeight i = 1 := by norm_num [uniformWeight, Fin.sum_univ_two]
  have h := contractionFactor_spec uniformWeight alternatingKernel hpos hsum
    alternating_stochastic alternating_reversible
  rw [alternating_abs] at h
  exact ⟨h.1.symm, h.2⟩

private noncomputable def nonuniformWeight : Fin 2 → ℝ := ![1 / 3, 2 / 3]
private noncomputable def resamplingKernel : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ j => nonuniformWeight j

/-- Resampling from nonuniform stationary weights kills every centered vector. The maximum
modulus is then zero (still attained), and the absolute gap is one. -/
example : l2ContractionFactor nonuniformWeight resamplingKernel = 0 ∧
    absoluteGap nonuniformWeight resamplingKernel = 1 := by
  have hpos (i : Fin 2) : 0 < nonuniformWeight i := by
    fin_cases i <;> norm_num [nonuniformWeight]
  have hsum : ∑ i, nonuniformWeight i = 1 := by norm_num [nonuniformWeight, Fin.sum_univ_two]
  have hP : resamplingKernel ∈ rowStochastic ℝ (Fin 2) :=
    mem_rowStochastic_iff_sum.mpr ⟨fun _ j => (hpos j).le, fun _ => hsum⟩
  have hrev : IsDetailedBalance nonuniformWeight resamplingKernel := fun i j => mul_comm _ _
  obtain ⟨heq, hgreatest, -⟩ :=
    contractionFactor_spec nonuniformWeight resamplingKernel hpos hsum hP hrev
  obtain ⟨r, hr, f, hf⟩ := hgreatest.1
  have hPf : resamplingKernel *ᵥ f.val = 0 := by
    funext i
    exact f.property.2
  have hr₀ : r = 0 := (smul_eq_zero.mp (hf.symm.trans hPf)).resolve_right f.property.1
  simp only [hr₀, abs_zero] at hr
  exact ⟨heq.symm.trans hr, by rw [absoluteGap_eq_one_sub, hr, sub_zero]⟩

private theorem uniformWeight_pos (i : Fin 2) : 0 < uniformWeight i := by
  fin_cases i <;> norm_num [uniformWeight]

private theorem uniformWeight_sum : ∑ i, uniformWeight i = 1 := by
  norm_num [uniformWeight, Fin.sum_univ_two]

private theorem alternating_signed : signedRayleighSup uniformWeight alternatingKernel = -1 := by
  rw [signedRayleighSup_eq_sSup, range_eq_singleton_of_centered _ (-1), csSup_singleton]
  intro f
  rw [centered_signed, neg_div, div_self (centered_self_pos f).ne']

/-- The alternating chain has Dirichlet gap two, one minus its signed supremum `-1`, and its lazy
version has absolute and ordinary gaps one. -/
example :
    MathlibExt.Probability.DirichletForm.spectralGap uniformWeight
        (fun i => (uniformWeight_pos i).le) uniformWeight_sum alternatingKernel = 2 ∧
      absoluteGap uniformWeight ((1 / 2 : ℝ) • (1 + alternatingKernel)) = 1 ∧
      MathlibExt.Probability.DirichletForm.spectralGap uniformWeight
        (fun i => (uniformWeight_pos i).le) uniformWeight_sum
        ((1 / 2 : ℝ) • (1 + alternatingKernel)) = 1 := by
  obtain ⟨hgap, hlazy, hhalf⟩ := spectralGap_eq_and_lazy uniformWeight alternatingKernel
    uniformWeight_pos uniformWeight_sum alternating_stochastic alternating_reversible
  rw [alternating_signed] at hgap
  norm_num at hgap
  refine ⟨hgap, ?_, ?_⟩
  · rw [hhalf, hgap]
    norm_num
  · rw [← hlazy, hhalf, hgap]
    norm_num

/-- Resampling from nonuniform stationary weights kills every centered vector, so its signed
supremum is zero and its Dirichlet gap one; its lazy version has absolute gap one half. -/
example :
    MathlibExt.Probability.DirichletForm.spectralGap nonuniformWeight
        (fun i => by fin_cases i <;> norm_num [nonuniformWeight])
        (by norm_num [nonuniformWeight, Fin.sum_univ_two]) resamplingKernel = 1 ∧
      absoluteGap nonuniformWeight ((1 / 2 : ℝ) • (1 + resamplingKernel)) = 1 / 2 := by
  have hpos (i : Fin 2) : 0 < nonuniformWeight i := by
    fin_cases i <;> norm_num [nonuniformWeight]
  have hsum : ∑ i, nonuniformWeight i = 1 := by norm_num [nonuniformWeight, Fin.sum_univ_two]
  have hP : resamplingKernel ∈ rowStochastic ℝ (Fin 2) :=
    mem_rowStochastic_iff_sum.mpr ⟨fun _ j => (hpos j).le, fun _ => hsum⟩
  have hrev : IsDetailedBalance nonuniformWeight resamplingKernel := fun i j => mul_comm _ _
  have hkill (f : MeanZeroVector nonuniformWeight) : resamplingKernel *ᵥ f.val = 0 := by
    funext i
    exact f.property.2
  let f₀ : MeanZeroVector nonuniformWeight := ⟨![2, -1], by
      intro h
      have h0 := congrFun h 0
      norm_num at h0,
    by norm_num [nonuniformWeight, Fin.sum_univ_two]⟩
  have hsigned : signedRayleighSup nonuniformWeight resamplingKernel = 0 := by
    rw [signedRayleighSup_eq_sSup]
    have hrange : (Set.range fun f : MeanZeroVector nonuniformWeight =>
        weightedPairing nonuniformWeight f.val (resamplingKernel *ᵥ f.val) /
          weightedPairing nonuniformWeight f.val f.val) = {0} := by
      ext x
      constructor
      · rintro ⟨f, rfl⟩
        simp [hkill f, weightedPairing_eq_sum]
      · intro hx
        rw [Set.mem_singleton_iff] at hx
        exact ⟨f₀, by simp [hkill f₀, weightedPairing_eq_sum, hx]⟩
    rw [hrange, csSup_singleton]
  obtain ⟨hgap, -, hhalf⟩ :=
    spectralGap_eq_and_lazy nonuniformWeight resamplingKernel hpos hsum hP hrev
  rw [hsigned, sub_zero] at hgap
  exact ⟨hgap, by rw [hhalf, hgap]⟩
