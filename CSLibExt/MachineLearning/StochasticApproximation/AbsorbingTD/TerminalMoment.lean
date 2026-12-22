/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.ExitMass
public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.ReachablePaths

/-!
# Terminal-moment bound for genuine episode mixtures
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped ENNReal
open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.Algorithms.Lean.MarkovDecision

namespace Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates

variable (S T : Type*) [Fintype S] [Fintype T]

/-- Genuine terminal mixture bound: the extended integral of a nonnegative
Borel function of the return coordinate under the episode law is bounded by
the total starting mass times a uniform terminal bound assumed only at
reachable terminals. The combined transition/exit rows are normalized, but the
starting weights need not sum to one, and absorption or unreachable-terminal
bounds are not needed. -/
theorem lintegral_return_le_startMass_mul (C : ChainData S T) (nu : S → ℝ)
    (hQ : ∀ s s', 0 ≤ C.Q s s') (hU : ∀ s j, 0 ≤ C.U s j)
    (hrow : ∀ s, (∑ s', C.Q s s') + (∑ j, C.U s j) = 1)
    (hnu : ∀ s, 0 ≤ nu s)
    (hsupp : ∀ s, 0 < nu s → Accessible S T C s)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) (K : ℝ≥0∞)
    (hterm : ∀ j, TerminalReachable S T C j →
      ∫⁻ y, F y ∂C.rho j ≤ K) :
    ∫⁻ ω : Episode S T, F (returnCoord S T ω) ∂episodeLaw S T C nu ≤
      ENNReal.ofReal (∑ s, nu s) * K := by
  classical
  have hret : Measurable (returnCoord S T) := measurable_snd
  have hFcomp : Measurable (fun ω : Episode S T => F (returnCoord S T ω)) :=
    hF.comp hret
  have hexpand : ∀ sk : Skel S T,
      ∫⁻ ω : Episode S T, F (returnCoord S T ω) ∂
        (skelWeight S T C.Q C.U nu sk •
          Measure.map (fun y : ℝ => (sk, y)) (C.rho sk.2.2)) =
        skelWeight S T C.Q C.U nu sk * ∫⁻ y, F y ∂C.rho sk.2.2 := by
    intro sk
    have hmap : Measurable (fun y : ℝ => (sk, y)) :=
      measurable_const.prodMk measurable_id
    rw [MeasureTheory.lintegral_smul_measure, smul_eq_mul,
      MeasureTheory.lintegral_map hFcomp hmap]
    simp only [returnCoord]
  have hbound : ∀ sk : Skel S T,
      ∫⁻ ω : Episode S T, F (returnCoord S T ω) ∂
        (skelWeight S T C.Q C.U nu sk •
          Measure.map (fun y : ℝ => (sk, y)) (C.rho sk.2.2)) ≤
        skelWeight S T C.Q C.U nu sk * K := by
    intro sk
    rw [hexpand sk]
    by_cases hw : skelWeight S T C.Q C.U nu sk = 0
    · simp only [hw, zero_mul, le_refl]
    · have hpos : 0 < skelWeight S T C.Q C.U nu sk :=
        pos_iff_ne_zero.mpr hw
      have hreach : TerminalReachable S T C sk.2.2 :=
        terminalReachable_of_pos_skelWeight S T C nu hsupp sk hpos
      have hle : ∫⁻ y, F y ∂C.rho sk.2.2 ≤ K := hterm sk.2.2 hreach
      exact mul_le_mul_of_nonneg_left hle bot_le
  have hsum : ∫⁻ ω : Episode S T, F (returnCoord S T ω)
      ∂episodeLaw S T C nu =
      ∑' sk : Skel S T, ∫⁻ ω : Episode S T, F (returnCoord S T ω) ∂
        (skelWeight S T C.Q C.U nu sk •
          Measure.map (fun y : ℝ => (sk, y)) (C.rho sk.2.2)) := by
    simp only [episodeLaw]
    rw [MeasureTheory.lintegral_sum_measure]
  rw [hsum]
  calc ∑' sk : Skel S T, ∫⁻ ω : Episode S T, F (returnCoord S T ω) ∂
          (skelWeight S T C.Q C.U nu sk •
            Measure.map (fun y : ℝ => (sk, y)) (C.rho sk.2.2))
        ≤ ∑' sk : Skel S T, skelWeight S T C.Q C.U nu sk * K :=
          tsum_le_tsum (fun sk => hbound sk)
    _ = (∑' sk : Skel S T, skelWeight S T C.Q C.U nu sk) * K :=
        ENNReal.tsum_mul_right
    _ ≤ ENNReal.ofReal (∑ s, nu s) * K := by
        exact mul_le_mul_of_nonneg_right
          (tsum_skelWeight_le_startMass S T C.Q C.U nu hQ hU hnu hrow) bot_le

/-- Genuine square integrability of the return coordinate: under an absorbing
model and accessibly supported nonnegative starts, the actual return
coordinate is square integrable under the genuine episode law. Only the
reachable-terminal second moments from the model are used; this assumes the
model's row/terminal moment conditions, not actual eventual absorption. -/
theorem returnCoord_memLp_two_supported (C : ChainData S T)
    (hmod : IsAbsorbingModel S T C) (nu : S → ℝ)
    (hnu : ∀ s, 0 ≤ nu s)
    (hsupp : ∀ s, 0 < nu s → Accessible S T C s) :
    MemLp (returnCoord S T) 2 (episodeLaw S T C nu) := by
  classical
  have hQ : ∀ s s', 0 ≤ C.Q s s' := hmod.Q_nonneg
  have hU : ∀ s j, 0 ≤ C.U s j := hmod.U_nonneg
  have hrow : ∀ s, (∑ s', C.Q s s') + (∑ j, C.U s j) = 1 := hmod.row_sum
  have hret : Measurable (returnCoord S T) := measurable_snd
  have haes_ret : AEStronglyMeasurable (returnCoord S T)
      (episodeLaw S T C nu) :=
    hret.aestronglyMeasurable
  let F : ℝ → ℝ≥0∞ := fun y => ‖y ^ 2‖ₑ
  have hsq_meas : Measurable (fun y : ℝ => y ^ 2) :=
    measurable_id'.pow_const 2
  have hF : Measurable F := hsq_meas.eNorm
  have hterm_fin : ∀ j, TerminalReachable S T C j →
      ∫⁻ y, F y ∂C.rho j < ⊤ := by
    intro j hj
    have hmem : MemLp (fun y => y) 2 (C.rho j) := hmod.rho_second j hj
    have haes_id : AEStronglyMeasurable (fun y : ℝ => y) (C.rho j) :=
      measurable_id.aestronglyMeasurable
    have hint : Integrable (fun y : ℝ => y ^ 2) (C.rho j) :=
      (MeasureTheory.memLp_two_iff_integrable_sq haes_id).mp hmem
    have hfi : HasFiniteIntegral (fun y : ℝ => y ^ 2) (C.rho j) :=
      hint.hasFiniteIntegral
    rw [MeasureTheory.hasFiniteIntegral_iff_eNorm] at hfi
    simpa only [F] using hfi
  let g : T → ℝ≥0∞ := fun j =>
    if TerminalReachable S T C j then ∫⁻ y, F y ∂C.rho j else 0
  have hg_lt : ∀ j ∈ (Finset.univ : Finset T), g j < ⊤ := by
    intro j _
    simp only [g]
    split
    · next h => exact hterm_fin j h
    · exact bot_lt_top
  let K : ℝ≥0∞ := ∑ j, g j
  have hKlt : K < ⊤ := by
    simpa only [K] using (ENNReal.sum_lt_top.mpr hg_lt)
  have hKbound : ∀ j, TerminalReachable S T C j → ∫⁻ y, F y ∂C.rho j ≤ K := by
    intro j hj
    have hgj : g j = ∫⁻ y, F y ∂C.rho j := by
      simp only [g, hj, reduceIte]
    rw [← hgj]
    simpa only [K] using
      (Finset.single_le_sum (fun i _ => bot_le) (Finset.mem_univ j))
  have hfirst := lintegral_return_le_startMass_mul S T C nu hQ hU hrow hnu hsupp
    F hF K hKbound
  have hlt : ∫⁻ ω : Episode S T, F (returnCoord S T ω)
      ∂episodeLaw S T C nu < ⊤ :=
    lt_of_le_of_lt hfirst
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKlt)
  have hsq_meas_ep : Measurable (fun ω : Episode S T => (returnCoord S T ω) ^ 2) :=
    hret.pow_const 2
  have haes_sq : AEStronglyMeasurable
      (fun ω : Episode S T => (returnCoord S T ω) ^ 2)
      (episodeLaw S T C nu) :=
    hsq_meas_ep.aestronglyMeasurable
  have hfi_sq : HasFiniteIntegral
      (fun ω : Episode S T => (returnCoord S T ω) ^ 2)
      (episodeLaw S T C nu) := by
    rw [MeasureTheory.hasFiniteIntegral_iff_eNorm]
    simpa only [F] using hlt
  have hint_sq : Integrable (fun ω : Episode S T => (returnCoord S T ω) ^ 2)
      (episodeLaw S T C nu) :=
    ⟨haes_sq, hfi_sq⟩
  exact (MeasureTheory.memLp_two_iff_integrable_sq haes_ret).mpr hint_sq

end Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates
