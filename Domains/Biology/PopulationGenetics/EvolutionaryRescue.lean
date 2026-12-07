/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.InhomogeneousLinearBirthDeath

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Evolutionary rescue in a deteriorating environment

Marrec and Bitbol (2020) model an asexual population of wild-type (`W`) and mutant (`M`)
organisms with carrying capacity `K`: an organism of type `i` divides at rate `f_i(t) (1 - N/K)`,
where `N` is the total population size and `f_i(t)` the time-dependent fitness, and dies at the
constant rate `g_i`. The wild type is described deterministically by
`dN_W/dt = [f_W(t) (1 - N_W/K) - g_W] N_W` (their Eq. (3)). While mutants are few
(`N_M ≪ N_W`), a mutant lineage is a linear birth–death process with birth rate
`f_M(t) (1 - N_W(t)/K)` and death rate `g_M`, and a mutant appearing at time `t₀` fixes with
probability `p_fix(t₀) = 1 / (1 + g_M ∫_{t₀}^∞ e^{ρ(t)} dt)`, where
`ρ(t) = ∫_{t₀}^t [g_M - f_M(u) (1 - N_W(u)/K)] du` (their Eqs. (4) and (5)).

## Main definitions

* `Model`: the parameters, the fitnesses and the deterministic wild-type trajectory.
* `Model.mutantBirthRate`: the birth rate `f_M(t) (1 - N_W(t)/K)` of a mutant lineage.
* `Model.rho`: the exponent `ρ` of Eq. (5).
* `Model.fixationProb`: the right side of Eq. (4).

## Main results

* `Model.fixationProb_spec`: for every solution `P`, with values in `[0, 1]`, of the master
  equation of the mutant lineage started from one mutant at a time `t₀ ≥ 0`,
  `1 - P t 0 → fixationProb M t₀` as `t → ∞`; and, in a deteriorating environment (`f_W → 0`,
  `g_W > 0`), the fixation probability of a mutant of constant fitness `c` with `0 < c` and
  `g_M ≤ c` tends to `1 - g_M / c` as `t₀ → ∞`.

The generic results on the linear birth–death process with time-varying rates are in
`MathlibExt.Probability.InhomogeneousLinearBirthDeath`.

## References

* L. Marrec and A.-F. Bitbol, *Adapt or perish: evolutionary rescue in a gradually deteriorating
  environment*, Genetics 216 (2020), 573–583, Eqs. (3)–(5) and Supporting Information, section 1.
-/

@[expose] public section

open Real Filter Topology Set MeasureTheory
open MathlibExt.Probability.InhomogeneousLinearBirthDeath (IsForwardSolution isForwardSolution_prob
  prob survivalProb survivalProb_eq_zero_of_le tendsto_survivalProb_atTop)

namespace Domains.Biology.PopulationGenetics.EvolutionaryRescue

/-- The data of the model of Marrec and Bitbol (2020) of an asexual population of wild-type (`W`)
and mutant (`M`) organisms, in which an organism of type `i` divides at rate `f_i(t) (1 - N / K)`,
with `N` the total population size, and dies at the constant rate `g_i`, the wild type being
described deterministically: a carrying capacity `K > 0`, fitnesses `f_W, f_M ≥ 0` continuous on
`[0, ∞)`, death rates `g_W, g_M ≥ 0`, and the wild-type population size `N_W(t)`, with
`0 < N_W(0) ≤ K`, which solves on `[0, ∞)` the equation `dN_W/dt = [f_W(t) (1 - N_W/K) - g_W] N_W`
(Marrec–Bitbol, Eq. (3)). Starting at or below the carrying capacity keeps `N_W ≤ K`
(`NW_le_K`), so that the division rates are nonnegative (`mutantBirthRate_nonneg`). -/
structure Model where
  /-- The carrying capacity `K`. -/
  K : ℝ
  /-- The wild-type fitness `f_W(t)`. -/
  fW : ℝ → ℝ
  /-- The mutant fitness `f_M(t)`. -/
  fM : ℝ → ℝ
  /-- The wild-type death rate `g_W`. -/
  gW : ℝ
  /-- The mutant death rate `g_M`. -/
  gM : ℝ
  /-- The deterministic wild-type population size `N_W(t)`. -/
  NW : ℝ → ℝ
  K_pos : 0 < K
  fW_nonneg : ∀ t, 0 ≤ t → 0 ≤ fW t
  fM_nonneg : ∀ t, 0 ≤ t → 0 ≤ fM t
  gW_nonneg : 0 ≤ gW
  gM_nonneg : 0 ≤ gM
  continuousOn_fW : ContinuousOn fW (Ici 0)
  continuousOn_fM : ContinuousOn fM (Ici 0)
  NW_zero_pos : 0 < NW 0
  NW_zero_le : NW 0 ≤ K
  hasDerivWithinAt_NW : ∀ t, 0 ≤ t →
    HasDerivWithinAt NW ((fW t * (1 - NW t / K) - gW) * NW t) (Ici 0) t

namespace Model

variable (M : Model)

/-- The division rate `f_M(t) (1 - N_W(t)/K)` of a mutant while mutants are few (`N_M ≪ N_W`):
the birth rate of a mutant lineage. -/
noncomputable def mutantBirthRate (t : ℝ) : ℝ := M.fM t * (1 - M.NW t / M.K)

/-- The exponent `ρ(t) = ∫_{t₀}^t [g_M - f_M(u) (1 - N_W(u)/K)] du` of a mutant appearing at time
`t₀` (Marrec–Bitbol, Eq. (5)). -/
noncomputable def rho (t₀ t : ℝ) : ℝ := ∫ u in t₀..t, (M.gM - M.fM u * (1 - M.NW u / M.K))

/-- The right side `1 / (1 + g_M ∫_{t₀}^∞ e^{ρ(t)} dt)` of Marrec–Bitbol, Eq. (4). The integral is
a lower Lebesgue integral in `ℝ≥0∞`, so the expression is `0` when `g_M > 0` and the integral
diverges, and `1` when `g_M = 0`. -/
noncomputable def fixationProb (t₀ : ℝ) : ℝ :=
  ((1 + ENNReal.ofReal M.gM * ∫⁻ t in Ioi t₀, ENNReal.ofReal (exp (M.rho t₀ t)))⁻¹).toReal

-- The wild-type trajectory is continuous on `[0, ∞)`.
lemma continuousOn_NW : ContinuousOn M.NW (Ici 0) := fun t ht ↦
  (M.hasDerivWithinAt_NW t ht).continuousWithinAt

lemma continuousOn_mutantBirthRate : ContinuousOn M.mutantBirthRate (Ici 0) :=
  M.continuousOn_fM.mul (continuousOn_const.sub (M.continuousOn_NW.div_const _))

-- `p_fix` is Kendall's survival probability of the mutant lineage.
lemma fixationProb_eq_survivalProb (t₀ : ℝ) :
    M.fixationProb t₀ = survivalProb M.mutantBirthRate (fun _ ↦ M.gM) t₀ := by
  rw [fixationProb, survivalProb]
  congr 3
  simp_rw [ENNReal.ofReal_mul M.gM_nonneg]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

/-! ### The wild type -/

-- The net growth rate `f_W(t) (1 - N_W(t)/K) - g_W` of the wild type is continuous on `[0, ∞)`.
private lemma continuousOn_wildRate :
    ContinuousOn (fun u ↦ M.fW u * (1 - M.NW u / M.K) - M.gW) (Ici 0) :=
  (M.continuousOn_fW.mul (continuousOn_const.sub (M.continuousOn_NW.div_const _))).sub
    continuousOn_const

-- `N_W(t) = N_W(0) exp (∫_0^t [f_W(u) (1 - N_W(u)/K) - g_W] du)`.
lemma NW_eq_exp {t : ℝ} (ht : 0 ≤ t) :
    M.NW t = M.NW 0 * exp (∫ u in (0 : ℝ)..t, (M.fW u * (1 - M.NW u / M.K) - M.gW)) := by
  set c : ℝ → ℝ := fun u ↦ M.fW u * (1 - M.NW u / M.K) - M.gW with hc_def
  set G : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, c u
  have hc : ContinuousOn c (Ici 0) := M.continuousOn_wildRate
  have hG : ∀ x, 0 ≤ x → HasDerivWithinAt G (c x) (Ici x) x := by
    intro x hx
    have hint : IntervalIntegrable c volume 0 x :=
      (hc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx
    exact intervalIntegral.integral_hasDerivWithinAt_right hint
      ((hc.mono fun y hy ↦ le_trans hx (le_of_lt hy)).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Ioi x)
      ((hc x hx).mono fun y hy ↦ le_trans hx (le_of_lt hy))
  have hGc : ContinuousOn G (Icc 0 t) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := t)
      (f := c) ((hc.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set (by rw [uIcc_of_le ht]))
    rwa [uIcc_of_le ht] at this
  set h : ℝ → ℝ := fun t ↦ M.NW t * exp (-G t)
  have hh : ∀ x ∈ Ico (0 : ℝ) t, HasDerivWithinAt h 0 (Ici x) x := by
    intro x hx
    have h1 := (M.hasDerivWithinAt_NW x hx.1).mono (Ici_subset_Ici.2 hx.1)
    have h2 := (hG x hx.1).neg.exp
    convert h1.mul h2 using 1
    simp only [hc_def]
    ring
  have hhc : ContinuousOn h (Icc 0 t) :=
    (M.continuousOn_NW.mono Icc_subset_Ici_self).mul hGc.neg.rexp
  have := constant_of_has_deriv_right_zero hhc hh t ⟨ht, le_rfl⟩
  simp only [h, G, intervalIntegral.integral_same, neg_zero, exp_zero, mul_one] at this
  have he : exp (-G t) * exp (G t) = 1 := by rw [← exp_add]; simp
  calc M.NW t = M.NW t * exp (-G t) * exp (G t) := by rw [mul_assoc, he, mul_one]
    _ = _ := by rw [this]

-- The wild type is present at every time: `N_W(t) > 0`.
lemma NW_pos {t : ℝ} (ht : 0 ≤ t) : 0 < M.NW t := by
  rw [M.NW_eq_exp ht]
  exact mul_pos M.NW_zero_pos (exp_pos _)

-- In a deteriorating environment (`f_W(t) → 0` while `g_W > 0`) the wild type vanishes:
-- `N_W(t) → 0`.
lemma tendsto_NW_atTop (hfW : Tendsto M.fW atTop (𝓝 0)) (hgW : 0 < M.gW) :
    Tendsto M.NW atTop (𝓝 0) := by
  set c : ℝ → ℝ := fun u ↦ M.fW u * (1 - M.NW u / M.K) - M.gW with hc_def
  have hc : ContinuousOn c (Ici 0) := M.continuousOn_wildRate
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (hfW.eventually (gt_mem_nhds (by linarith : 0 < M.gW / 2)))
  set t₂ := max t₁ 0
  have hct : ∀ u, t₂ ≤ u → c u ≤ -(M.gW / 2) := by
    intro u hu
    have hu0 : 0 ≤ u := (le_max_right _ _).trans hu
    have hf := ht₁ u ((le_max_left _ _).trans hu)
    have hN := M.NW_pos hu0
    have hfW0 := M.fW_nonneg u hu0
    have : M.fW u * (1 - M.NW u / M.K) ≤ M.fW u := by
      have : 0 < M.NW u / M.K := div_pos hN M.K_pos
      nlinarith
    simp only [hc_def]
    linarith
  have hint : ∀ v w, 0 ≤ v → v ≤ w → IntervalIntegrable c volume v w := fun v w hv hvw ↦
    (hc.mono (Icc_subset_Ici_iff hvw |>.2 hv)).intervalIntegrable_of_Icc hvw
  have hbound : ∀ t, t₂ ≤ t →
      ∫ u in (0 : ℝ)..t, c u ≤ (∫ u in (0 : ℝ)..t₂, c u) - M.gW / 2 * (t - t₂) := by
    intro t ht
    have h0 : (0 : ℝ) ≤ t₂ := le_max_right _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 t₂ le_rfl h0)
      (hint t₂ t h0 ht)]
    have := intervalIntegral.integral_mono_on ht (hint t₂ t h0 ht)
      (intervalIntegrable_const (c := -(M.gW / 2))) fun u hu ↦ hct u hu.1
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have hlin : Tendsto (fun t ↦ (∫ u in (0 : ℝ)..t₂, c u) - M.gW / 2 * (t - t₂)) atTop atBot := by
    have h1 : Tendsto (fun t : ℝ ↦ t - t₂) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-t₂) tendsto_id).congr fun t ↦ by simp [sub_eq_add_neg]
    have h2 := h1.const_mul_atTop_of_neg (by linarith : -(M.gW / 2) < 0)
    have h3 := tendsto_atBot_add_const_left atTop (∫ u in (0 : ℝ)..t₂, c u) h2
    refine h3.congr fun t ↦ ?_
    ring
  have hG : Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, c u) atTop atBot :=
    tendsto_atBot_mono' atTop ((eventually_ge_atTop t₂).mono hbound) hlin
  have := (tendsto_exp_atBot.comp hG).const_mul (M.NW 0)
  rw [mul_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [Function.comp_apply]
  rw [M.NW_eq_exp ht]

-- The wild type stays at or below the carrying capacity: `N_W(t) ≤ K`. With
-- `a = f_W N_W / K`, `(1 - N_W/K) exp (∫_0^t a)` has derivative `g_W (N_W/K) exp (∫_0^t a) ≥ 0`.
lemma NW_le_K {t : ℝ} (ht : 0 ≤ t) : M.NW t ≤ M.K := by
  set a : ℝ → ℝ := fun u ↦ M.fW u * (M.NW u / M.K) with ha_def
  have hac : ContinuousOn a (Ici 0) := M.continuousOn_fW.mul (M.continuousOn_NW.div_const _)
  set A : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, a u
  have hAc : ContinuousOn A (Icc 0 t) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := t)
      (f := a) ((hac.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set (by rw [uIcc_of_le ht]))
    rwa [uIcc_of_le ht] at this
  set h : ℝ → ℝ := fun t ↦ (1 - M.NW t / M.K) * exp (A t)
  have hhc : ContinuousOn h (Icc 0 t) :=
    (continuousOn_const.sub ((M.continuousOn_NW.mono Icc_subset_Ici_self).div_const _)).mul
      hAc.rexp
  have hderiv : ∀ x ∈ interior (Icc 0 t),
      HasDerivWithinAt h (M.gW * (M.NW x / M.K) * exp (A x)) (interior (Icc 0 t)) x := by
    intro x hx
    rw [interior_Icc] at hx
    have hN := (M.hasDerivWithinAt_NW x hx.1.le).hasDerivAt (Ici_mem_nhds hx.1)
    have hA : HasDerivAt A (a x) x :=
      intervalIntegral.integral_hasDerivAt_right
        ((hac.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx.1.le)
        ((hac.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi x hx.1)
        (hac.continuousAt (Ici_mem_nhds hx.1))
    have := ((hN.div_const M.K).const_sub 1).mul hA.exp
    convert this.hasDerivWithinAt using 1
    have := M.K_pos.ne'
    simp only [ha_def]
    field_simp
    ring
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hhc hderiv fun x hx ↦ by
    rw [interior_Icc] at hx
    have := div_pos (M.NW_pos hx.1.le) M.K_pos
    have := M.gW_nonneg
    positivity
  have h0t : h 0 ≤ h t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have h0 : 0 ≤ h 0 := by
    simp only [h, A, intervalIntegral.integral_same, exp_zero, mul_one, sub_nonneg]
    exact (div_le_one M.K_pos).2 M.NW_zero_le
  have : 0 ≤ 1 - M.NW t / M.K := (mul_nonneg_iff_of_pos_right (exp_pos _)).1 (h0.trans h0t)
  rwa [sub_nonneg, div_le_one M.K_pos] at this

-- The birth rate of a mutant lineage is nonnegative on `[0, ∞)`.
lemma mutantBirthRate_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ M.mutantBirthRate t :=
  mul_nonneg (M.fM_nonneg t ht) (sub_nonneg.2 ((div_le_one M.K_pos).2 (M.NW_le_K ht)))

-- Kendall's law of the mutant lineage started at any `t₀ ≥ 0` solves its master equation, so the
-- hypothesis of the first part of `fixationProb_spec` holds for every model.
lemma isForwardSolution_prob_mutant {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsForwardSolution M.mutantBirthRate (fun _ ↦ M.gM) t₀
      (prob M.mutantBirthRate (fun _ ↦ M.gM) t₀) :=
  isForwardSolution_prob (M.continuousOn_mutantBirthRate.mono (Ici_subset_Ici.2 ht₀))
    continuousOn_const (fun _ hu ↦ M.mutantBirthRate_nonneg (ht₀.trans hu))
    (fun _ _ ↦ M.gM_nonneg)

/-! ### The fixation probability -/

-- When `f_M = c` and the wild type vanishes, the birth rate of a mutant lineage tends to `c`.
private lemma tendsto_mutantBirthRate {c : ℝ} (hfM : ∀ t, 0 ≤ t → M.fM t = c)
    (hNW : Tendsto M.NW atTop (𝓝 0)) : Tendsto M.mutantBirthRate atTop (𝓝 c) := by
  have : Tendsto (fun t ↦ c * (1 - M.NW t / M.K)) atTop (𝓝 (c * (1 - 0 / M.K))) :=
    (tendsto_const_nhds.sub (hNW.div_const _)).const_mul c
  rw [zero_div, sub_zero, mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [mutantBirthRate, hfM t ht]

/-- **Fixation probability of a mutant under time-varying birth and death rates** (Marrec and
Bitbol 2020, Eqs. (4) and (5) and Supporting Information, section 1; the extinction probability of
a linear birth–death process with time-varying rates is due to Kendall 1948). In the model `M`:

1. Let a single mutant appear at time `t₀ ≥ 0`, and let `P t i`, the probability of `i` mutants at
   time `t`, solve with values in `[0, 1]` the master equation of the linear birth–death process
   with birth rate `f_M(t) (1 - N_W(t)/K)` and death rate `g_M` started from one mutant at time
   `t₀` (`IsForwardSolution`). Then the probability that the mutant lineage never dies out,
   `p_fix(t₀) = 1 - lim_{t → ∞} P t 0`, is
   `1 / (1 + g_M ∫_{t₀}^∞ e^{ρ(t)} dt)` with `ρ(t) = ∫_{t₀}^t [g_M - f_M(u) (1 - N_W(u)/K)] du`
   (`fixationProb M t₀`, which is `0` when `g_M > 0` and the integral diverges).
2. In a deteriorating environment, where `f_W(t) → 0` while `g_W > 0`, so that the wild type is
   present at every time (`NW_pos`) but vanishes (`tendsto_NW_atTop`), the fixation probability of
   a mutant of constant fitness `f_M = c`, with `0 < c` and `g_M ≤ c`, tends to `1 - g_M / c` as
   `t₀ → ∞`. -/
theorem fixationProb_spec :
    (∀ t₀, 0 ≤ t₀ → ∀ P : ℝ → ℕ → ℝ, IsForwardSolution M.mutantBirthRate (fun _ ↦ M.gM) t₀ P →
      Tendsto (fun t ↦ 1 - P t 0) atTop (𝓝 (M.fixationProb t₀))) ∧
    (∀ c, 0 < c → M.gM ≤ c → (∀ t, 0 ≤ t → M.fM t = c) → Tendsto M.fW atTop (𝓝 0) →
      0 < M.gW → Tendsto M.fixationProb atTop (𝓝 (1 - M.gM / c))) := by
  constructor
  · intro t₀ ht₀ P hP
    rw [M.fixationProb_eq_survivalProb]
    exact hP.tendsto_one_sub (M.continuousOn_mutantBirthRate.mono (Ici_subset_Ici.2 ht₀))
      continuousOn_const fun _ _ ↦ M.gM_nonneg
  · intro c hc hgc hfM hfW hgW
    have hNW := M.tendsto_NW_atTop hfW hgW
    have hfun : M.fixationProb = fun t₀ ↦ survivalProb M.mutantBirthRate (fun _ ↦ M.gM) t₀ :=
      funext M.fixationProb_eq_survivalProb
    rcases hgc.lt_or_eq with hlt | heq
    · rw [hfun]
      exact tendsto_survivalProb_atTop M.gM_nonneg hlt M.continuousOn_mutantBirthRate
        (M.tendsto_mutantBirthRate hfM hNW)
    · have h0 : ∀ t₀, 0 ≤ t₀ → M.fixationProb t₀ = 0 := by
        intro t₀ ht₀
        rw [M.fixationProb_eq_survivalProb]
        refine survivalProb_eq_zero_of_le (heq ▸ hc) fun u hu ↦ ?_
        have hu0 : 0 ≤ u := ht₀.trans hu
        have : 0 < M.NW u / M.K := div_pos (M.NW_pos hu0) M.K_pos
        rw [mutantBirthRate, hfM u hu0, heq]
        nlinarith
      rw [heq, div_self hc.ne', sub_self]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [h0 t ht]

end Model

end Domains.Biology.PopulationGenetics.EvolutionaryRescue
