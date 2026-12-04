/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.ExtremeInvariant
public import Mathlib.Dynamics.Flow
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Invariant measures of semiflows: time averages, attractors and coboundaries

For a curve `γ : ℝ → X` and `a < b`, the *time-average measure* of `γ` over `(a, b]` is the
probability measure `(b - a)⁻¹ γ_* (Lebesgue on (a, b])`, whose integral of `g` is the time average
`(b - a)⁻¹ ∫_a^b g (γ s) ds`. For a complete trajectory of a continuous semiflow `Φ` (a curve with
`γ (s + t) = Φ t (γ s)` for all real `s` and `t ≥ 0`), the time-average measures over `(-T, 0]`
(respectively `(0, T]`) accumulate, as `T → ∞`, at invariant probability measures carried by the
`α`-limit set (respectively the `ω`-limit set) of the trajectory: this is the argument of the
Krylov–Bogolyubov theorem, run for continuous time.

The same argument along a forward orbit gives the Krylov–Bogolyubov theorem for a continuous
semiflow on a metric space: every nonempty compact forward-invariant set carries an invariant
probability measure (`exists_mem_invariantProbabilityMeasures_of_mapsTo`). Further facts are
recorded: the `ω`-limit set of an orbit attracted by a compact set is nonempty and lies in that
set; an invariant probability measure of a family of maps is carried by every closed set that
attracts every point (`measure_eq_one_of_forall_eventually_mem`); and the integral of an
integrable coboundary `φ ∘ T - φ` of a measure-preserving map of a finite measure space vanishes
even when `φ` itself is not integrable (`integral_comp_sub_eq_zero`).

## Main definitions

* `timeAverageMeasure γ a b`: the time-average measure of `γ` over `(a, b]`.

## Main results

* `integral_timeAverageMeasure`: its integrals are time averages.
* `exists_mem_invariantProbabilityMeasures_alphaLimit`: an invariant probability measure carried
  by the `α`-limit set of a trajectory whose past stays in a compact set, at which the integral of
  every bounded continuous function is a limit point of its backward time averages.
* `exists_mem_invariantProbabilityMeasures_omegaLimit`: the same for the `ω`-limit set and
  forward time averages.
* `exists_mem_invariantProbabilityMeasures_of_mapsTo`: a nonempty compact forward-invariant set
  of a continuous semiflow on a metric space carries an invariant probability measure.
* `omegaLimit_subset_of_forall_eventually_mem`, `nonempty_omegaLimit_of_forall_eventually_mem`:
  the `ω`-limit set of an orbit attracted by a closed set lies in it, and is nonempty when the set
  is compact.
* `measure_eq_one_of_forall_eventually_mem`: invariant probability measures are carried by
  attracting closed sets.
* `integral_comp_sub_eq_zero`: integrable coboundaries have integral zero.

## References

* N. Kryloff and N. Bogoliouboff, *La théorie générale de la mesure dans son application à
  l'étude des systèmes dynamiques de la mécanique non linéaire*, Ann. of Math. 38 (1937), 65–113.
* J. Hofbauer and S. J. Schreiber, *Permanence via invasion graphs*, J. Math. Biol. 85 (2022) 54,
  Appendix A, proof of Lemma 2 (backward and forward empirical measures of a trajectory).
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal BoundedContinuousFunction omegaLimit

namespace MathlibExt.Dynamics.Ergodic

variable {X : Type*} [MeasurableSpace X]

/-- **Time-average measure of a curve.** For `γ : ℝ → X` and reals `a, b`, the measure
`(ENNReal.ofReal (b - a))⁻¹ • γ_* (Lebesgue measure restricted to (a, b])` on `X`: the
pushforward by `γ` of Lebesgue measure on `(a, b]`, divided by `b - a` in `ℝ≥0∞`, where
`(ENNReal.ofReal 0)⁻¹ = ∞`.

Source: J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Appendix A, proof of
Lemma 2 (the empirical measures `η_t^±` of a trajectory). -/
noncomputable def timeAverageMeasure (γ : ℝ → X) (a b : ℝ) : Measure X :=
  (ENNReal.ofReal (b - a))⁻¹ • (volume.restrict (Ioc a b)).map γ

variable {γ : ℝ → X} {a b : ℝ}

theorem timeAverageMeasure_apply (hγ : Measurable γ) {s : Set X} (hs : MeasurableSet s) :
    timeAverageMeasure γ a b s = (ENNReal.ofReal (b - a))⁻¹ * volume (Ioc a b ∩ γ ⁻¹' s) := by
  rw [timeAverageMeasure, smul_apply, Measure.map_apply hγ hs, Measure.restrict_apply (hγ hs),
    smul_eq_mul, inter_comm]

theorem isProbabilityMeasure_timeAverageMeasure (hγ : Measurable γ) (hab : a < b) :
    IsProbabilityMeasure (timeAverageMeasure γ a b) := by
  constructor
  rw [timeAverageMeasure_apply hγ MeasurableSet.univ, preimage_univ, inter_univ, Real.volume_Ioc,
    ENNReal.inv_mul_cancel (by simpa using hab) ENNReal.ofReal_ne_top]

/- A time-average measure over a window that the curve spends in a measurable set `C` gives `C`
full measure. -/
theorem timeAverageMeasure_eq_one (hγ : Measurable γ) (hab : a < b) {C : Set X}
    (hC : MeasurableSet C) (hmem : ∀ s ∈ Ioc a b, γ s ∈ C) : timeAverageMeasure γ a b C = 1 := by
  rw [timeAverageMeasure_apply hγ hC, inter_eq_left.2 fun s hs => hmem s hs, Real.volume_Ioc,
    ENNReal.inv_mul_cancel (by simpa using hab) ENNReal.ofReal_ne_top]

/-- **Integrals against a time-average measure are time averages.** For `a ≤ b`, measurable `γ`
and strongly measurable `g : X → ℝ`, `∫ g d(timeAverageMeasure γ a b) = (b - a)⁻¹ ∫_a^b g (γ s) ds`.

Source: derived here. -/
theorem integral_timeAverageMeasure (hγ : Measurable γ) (hab : a ≤ b) {g : X → ℝ}
    (hg : StronglyMeasurable g) :
    ∫ x, g x ∂(timeAverageMeasure γ a b) = (b - a)⁻¹ * ∫ s in a..b, g (γ s) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp [timeAverageMeasure]
  rw [timeAverageMeasure, integral_smul_measure,
    integral_map hγ.aemeasurable hg.aestronglyMeasurable, intervalIntegral.integral_of_le hab.le,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_nonneg.2 hab.le), smul_eq_mul]

/- Averages over `[0, T]` of a bounded continuous function that tends to `0` tend to `0`. -/
private theorem tendsto_average_atTop {F : ℝ → ℝ} (hF : Continuous F) {C : ℝ}
    (hC : ∀ s, |F s| ≤ C) (hlim : Tendsto F atTop (𝓝 0)) :
    Tendsto (fun T => T⁻¹ * ∫ s in (0 : ℝ)..T, F s) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (half_pos hε)
  set S' := max S 0 with hS'
  refine ⟨max (S' + 1) (4 * C * S' / ε + 1), fun T hT => ?_⟩
  have hT1 : S' + 1 ≤ T := le_of_max_le_left hT
  have hT2 : 4 * C * S' / ε + 1 ≤ T := le_of_max_le_right hT
  have hS'0 : 0 ≤ S' := le_max_right _ _
  have hTpos : 0 < T := by linarith
  have hint : ∀ u v : ℝ, IntervalIntegrable F volume u v := fun u v =>
    hF.intervalIntegrable u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 S') (hint S' T)]
  have h1 : ‖∫ s in (0 : ℝ)..S', F s‖ ≤ C * |S' - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => by
      simpa [Real.norm_eq_abs] using hC s
  have h2 : ‖∫ s in S'..T, F s‖ ≤ ε / 2 * |T - S'| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [uIoc_of_le (by linarith)] at hs
    have := hS s (le_trans (le_max_left _ _) hs.1.le)
    rw [dist_zero_right] at this
    exact this.le
  rw [abs_of_nonneg (by simp [hS'0] : (0 : ℝ) ≤ S' - 0), sub_zero] at h1
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ T - S')] at h2
  rw [dist_zero_right, norm_mul, norm_inv, Real.norm_of_nonneg hTpos.le]
  have hsum : ‖(∫ s in (0 : ℝ)..S', F s) + ∫ s in S'..T, F s‖ ≤ C * S' + ε / 2 * (T - S') :=
    (norm_add_le _ _).trans (add_le_add h1 h2)
  rw [inv_mul_lt_iff₀ hTpos]
  have hCS : 4 * C * S' / ε ≤ T := by linarith
  have hCS' : C * S' ≤ ε * T / 4 := by
    rw [div_le_iff₀ hε] at hCS
    linarith
  nlinarith

/- Averages over `[-T, 0]` of a bounded continuous function that tends to `0` at `-∞` tend to
`0`. -/
private theorem tendsto_average_atBot {F : ℝ → ℝ} (hF : Continuous F) {C : ℝ}
    (hC : ∀ s, |F s| ≤ C) (hlim : Tendsto F atBot (𝓝 0)) :
    Tendsto (fun T => T⁻¹ * ∫ s in -T..0, F s) atTop (𝓝 0) := by
  have h := tendsto_average_atTop (F := fun s => F (-s)) (hF.comp continuous_neg) (fun s => hC _)
    (hlim.comp tendsto_neg_atTop_atBot)
  refine h.congr fun T => ?_
  rw [intervalIntegral.integral_comp_neg (fun s => F s), neg_zero]

omit [MeasurableSpace X] in
/- A complete trajectory of a continuous semiflow is continuous. -/
private theorem continuous_of_trajectory [TopologicalSpace X] (Φ : Flow ℝ≥0 X)
    (hγ : ∀ (s : ℝ) (t : ℝ≥0), γ (s + t) = Φ t (γ s)) : Continuous γ := by
  refine continuous_iff_continuousAt.2 fun s₀ => ?_
  have hcont : Continuous fun s : ℝ => Φ (s - (s₀ - 1)).toNNReal (γ (s₀ - 1)) :=
    Φ.continuous (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))
      continuous_const
  refine hcont.continuousAt.congr ?_
  filter_upwards [lt_mem_nhds (show s₀ - 1 < s₀ by linarith)] with s hs
  rw [← hγ, Real.coe_toNNReal _ (by linarith)]
  congr 1
  ring

variable [MetricSpace X] [BorelSpace X]

/- The core of both directions: given windows `(a T, b T]` of length `T`, along which the
trajectory lies in a compact set `C` and spends an asymptotically negligible fraction of time far
from a nonempty closed set `A`, the time-average measures accumulate at an invariant probability
measure carried by `A`, at which every bounded continuous integral is a limit of time averages
along an ultrafilter. -/
private theorem exists_cluster_invariant (Φ : Flow ℝ≥0 X) (hγc : Continuous γ)
    {a b : ℝ → ℝ} (hab : ∀ T, b T - a T = T)
    (hγw : ∀ T, 0 < T → ∀ s ∈ Icc (a T) (b T), ∀ t : ℝ≥0, γ (s + t) = Φ t (γ s))
    {C : Set X} (hC : IsCompact C) (hγC : ∀ T, 0 < T → ∀ s ∈ Ioc (a T) (b T), γ s ∈ C)
    {A : Set X} (hA : IsClosed A) (hAne : A.Nonempty)
    (hfar : Tendsto (fun T => T⁻¹ * ∫ s in a T..b T, min 1 (infDist (γ s) A)) atTop (𝓝 0)) :
    ∃ μ ∈ invariantProbabilityMeasures Φ, μ A = 1 ∧
      ∀ g : X →ᵇ ℝ, (∀ c, (∀ᶠ T in atTop, c ≤ T⁻¹ * ∫ s in a T..b T, g (γ s)) →
          c ≤ ∫ x, g x ∂μ) ∧
        (∀ c, (∀ᶠ T in atTop, T⁻¹ * ∫ s in a T..b T, g (γ s) ≤ c) → ∫ x, g x ∂μ ≤ c) := by
  classical
  have hγm : Measurable γ := hγc.measurable
  have hlt : ∀ T, 0 < T → a T < b T := fun T hT => by linarith [hab T]
  -- the time-average measures as probability measures (a Dirac mass for `T ≤ 0`)
  set u : ℝ → ProbabilityMeasure X := fun T =>
    if hT : 0 < T then
      ⟨timeAverageMeasure γ (a T) (b T), isProbabilityMeasure_timeAverageMeasure hγm (hlt T hT)⟩
    else ⟨Measure.dirac (γ 0), inferInstance⟩ with hu
  have hu_eq : ∀ T, 0 < T → (u T : Measure X) = timeAverageMeasure γ (a T) (b T) := fun T hT => by
    simp [hu, hT]
  have hu_int : ∀ T, 0 < T → ∀ g : X →ᵇ ℝ,
      ∫ x, g x ∂(u T : Measure X) = T⁻¹ * ∫ s in a T..b T, g (γ s) := fun T hT g => by
    rw [hu_eq T hT, integral_timeAverageMeasure hγm (hlt T hT).le g.continuous.stronglyMeasurable,
      hab T]
  -- a cluster point exists by compactness
  obtain ⟨μ, -, hμ⟩ := (isCompact_setOf_measure_eq_one hC).exists_mapClusterPt (f := atTop)
    (u := u) (by
      rw [le_principal_iff, mem_map]
      filter_upwards [eventually_gt_atTop 0] with T hT
      change (u T : Measure X) C = 1
      rw [hu_eq T hT]
      exact timeAverageMeasure_eq_one hγm (hlt T hT) hC.measurableSet (hγC T hT))
  obtain ⟨U, hUle, hUμ⟩ := mapClusterPt_iff_ultrafilter.1 hμ
  have hlimU : ∀ g : X →ᵇ ℝ, Tendsto (fun T => T⁻¹ * ∫ s in a T..b T, g (γ s)) (U : Filter ℝ)
      (𝓝 (∫ x, g x ∂(μ : Measure X))) := by
    intro g
    refine ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hUμ) g).congr' ?_
    filter_upwards [hUle (eventually_gt_atTop 0)] with T hT
    exact hu_int T hT g
  refine ⟨μ, ⟨fun t => ?_, inferInstance⟩, ?_, fun g => ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
  · -- invariance: the defect of a time average under `Φ t` is at most `2 t ‖g‖ / T`
    have hΦt : Continuous (Φ t) := Φ.continuous_toFun t
    refine ⟨hΦt.measurable, ?_⟩
    have : IsFiniteMeasure (Measure.map (Φ t) (μ : Measure X)) := inferInstance
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    rw [integral_map hΦt.aemeasurable g.continuous.aestronglyMeasurable]
    refine ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hΦt hμ ?_
    have hbound : ∀ T, 0 < T →
        ‖(∫ x, (g ∘ Φ t) x ∂(u T : Measure X)) - ∫ x, g x ∂(u T : Measure X)‖ ≤
          T⁻¹ * (2 * t * ‖g‖) := by
      intro T hT
      have hgt : ∫ x, (g ∘ Φ t) x ∂(u T : Measure X) =
          T⁻¹ * ∫ s in a T..b T, g (γ (s + t)) := by
        rw [hu_eq T hT, integral_timeAverageMeasure hγm (hlt T hT).le
          (g.continuous.comp hΦt).stronglyMeasurable, hab T]
        congr 1
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le (hlt T hT).le] at hs
        simp only [Function.comp_apply, hγw T hT s hs t]
      rw [hgt, hu_int T hT g, ← mul_sub, intervalIntegral.integral_comp_add_right
        (fun s => g (γ s)), norm_mul, norm_inv, Real.norm_of_nonneg hT.le]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hT.le)
      have hgi : ∀ u v : ℝ, IntervalIntegrable (fun s => g (γ s)) volume u v := fun u v =>
        (g.continuous.comp hγc).intervalIntegrable u v
      rw [intervalIntegral.integral_interval_sub_interval_comm' (hgi _ _) (hgi _ _) (hgi _ _)]
      have hseg : ∀ u : ℝ, ‖∫ s in u..u + t, g (γ s)‖ ≤ t * ‖g‖ := fun u => by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := u + t)
          (C := ‖g‖) (f := fun s => g (γ s)) fun s _ => g.norm_coe_le_norm _
        rwa [add_sub_cancel_left, abs_of_nonneg (NNReal.coe_nonneg t), mul_comm] at this
      calc ‖(∫ s in b T..b T + t, g (γ s)) - ∫ s in a T..a T + t, g (γ s)‖
          ≤ ‖∫ s in b T..b T + t, g (γ s)‖ + ‖∫ s in a T..a T + t, g (γ s)‖ := norm_sub_le _ _
        _ ≤ t * ‖g‖ + t * ‖g‖ := add_le_add (hseg _) (hseg _)
        _ = 2 * t * ‖g‖ := by ring
    have hlim0 : Tendsto (fun T : ℝ => T⁻¹ * (2 * t * ‖g‖)) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.mul_const (2 * (t : ℝ) * ‖g‖)
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact hbound T hT
  · -- carried by `A`: the integral of `min 1 (infDist · A)` vanishes
    set φ : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun x => min 1 (infDist x A), continuous_const.min (continuous_infDist_pt A)⟩ 1
      (fun x y => by
        simp only [ContinuousMap.coe_mk, Real.dist_eq]
        have h0x : 0 ≤ min 1 (infDist x A) := le_min zero_le_one infDist_nonneg
        have h0y : 0 ≤ min 1 (infDist y A) := le_min zero_le_one infDist_nonneg
        have h1x : min 1 (infDist x A) ≤ 1 := min_le_left _ _
        have h1y : min 1 (infDist y A) ≤ 1 := min_le_left _ _
        rw [abs_le]
        constructor <;> linarith) with hφ
    have hφint : ∫ x, φ x ∂(μ : Measure X) = 0 :=
      tendsto_nhds_unique (hlimU φ) (hfar.mono_left hUle)
    have hφnn : 0 ≤ (fun x => φ x) := fun x => le_min zero_le_one infDist_nonneg
    have hae := (integral_eq_zero_iff_of_nonneg hφnn (φ.integrable _)).1 hφint
    have hAc : (μ : Measure X) Aᶜ = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hae)
      change φ x ≠ 0
      have hpos : 0 < infDist x A := (hA.notMem_iff_infDist_pos hAne).1 hx
      exact (lt_min zero_lt_one hpos).ne'
    rw [prob_compl_eq_zero_iff hA.measurableSet] at hAc
    exact hAc
  · exact ge_of_tendsto (hlimU g) (hUle hc)
  · exact le_of_tendsto (hlimU g) (hUle hc)

/-- **Invariant measures on the `α`-limit set of a trajectory.** Let `Φ` be a continuous semiflow
on a metric space `X` with its Borel σ-algebra, and `γ : ℝ → X` a complete trajectory of `Φ`
(`γ (s + t) = Φ t (γ s)` for all real `s` and `t ≥ 0`) whose past `γ (s)`, `s ≤ 0`, lies in a
compact set `C`. Then there is an invariant Borel probability measure `μ` of `Φ` carried by the
`α`-limit set `{p | MapClusterPt p atBot γ}` of `γ` such that, for every bounded continuous
`g : X → ℝ` and real `c`, if `c ≤ T⁻¹ ∫_{-T}^0 g (γ s) ds` for all large `T` then
`c ≤ ∫ g dμ`, and if `T⁻¹ ∫_{-T}^0 g (γ s) ds ≤ c` for all large `T` then `∫ g dμ ≤ c`.

Source: J. Hofbauer and S. J. Schreiber, *Permanence via invasion graphs*, J. Math. Biol. 85
(2022) 54, Appendix A, proof of Lemma 2 (the backward empirical measures `η_t^-` and the
Krylov–Bogolyubov argument); N. Kryloff and N. Bogoliouboff, Ann. of Math. 38 (1937), 65–113. -/
theorem exists_mem_invariantProbabilityMeasures_alphaLimit (Φ : Flow ℝ≥0 X)
    (hγ : ∀ (s : ℝ) (t : ℝ≥0), γ (s + t) = Φ t (γ s)) {C : Set X} (hC : IsCompact C)
    (hγC : ∀ s ≤ 0, γ s ∈ C) :
    ∃ μ ∈ invariantProbabilityMeasures Φ, μ {p | MapClusterPt p atBot γ} = 1 ∧
      ∀ g : X →ᵇ ℝ, (∀ c, (∀ᶠ T in atTop, c ≤ T⁻¹ * ∫ s in -T..0, g (γ s)) →
          c ≤ ∫ x, g x ∂μ) ∧
        (∀ c, (∀ᶠ T in atTop, T⁻¹ * ∫ s in -T..0, g (γ s) ≤ c) → ∫ x, g x ∂μ ≤ c) := by
  have hγc : Continuous γ := continuous_of_trajectory Φ hγ
  set A := {p | MapClusterPt p atBot γ} with hAdef
  have hAω : A = ω atBot (fun t (_ : Unit) => γ t) {()} := by
    ext p
    rw [mem_omegaLimit_singleton_iff_mapClusterPt]
    rfl
  have hCev : ∀ᶠ t in atBot, MapsTo (fun (_ : Unit) => γ t) {()} C := by
    filter_upwards [eventually_le_atBot 0] with t ht
    exact fun _ _ => hγC t ht
  have hAcl : IsClosed A := hAω ▸ isClosed_omegaLimit _ _ _
  have hAne : A.Nonempty := by
    rw [hAω]
    refine nonempty_omegaLimit_of_isCompact_absorbing _ _ _ hC ⟨Iic 0, Iic_mem_atBot 0, ?_⟩
      (singleton_nonempty _)
    refine closure_minimal ?_ hC.isClosed
    rintro _ ⟨t, ht, _, -, rfl⟩
    exact hγC t ht
  -- `γ s` approaches `A` as `s → -∞`
  have happroach : Tendsto (fun s => min 1 (infDist (γ s) A)) atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hev := eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset atBot
      (fun t (_ : Unit) => γ t) {()} hC hCev (isOpen_thickening (δ := ε) (E := A))
      (hAω ▸ self_subset_thickening hε A)
    filter_upwards [hev] with s hs
    have hmem : γ s ∈ thickening ε A := hs rfl
    rw [mem_thickening_iff_infDist_lt hAne] at hmem
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_min zero_le_one infDist_nonneg)]
    exact (min_le_right _ _).trans_lt hmem
  have hfar := tendsto_average_atBot ((continuous_const.min
    (continuous_infDist_pt A)).comp hγc) (C := 1) (fun s => by
      change |min 1 (infDist (γ s) A)| ≤ 1
      rw [abs_of_nonneg (le_min zero_le_one infDist_nonneg)]
      exact min_le_left _ _) happroach
  obtain ⟨μ, hμ, hμA, hμg⟩ := exists_cluster_invariant Φ hγc (a := fun T => -T)
    (b := fun _ => 0) (fun T => by ring) (fun _ _ s _ t => hγ s t) hC
    (fun T _ s hs => hγC s hs.2) hAcl hAne hfar
  exact ⟨μ, hμ, hμA, hμg⟩

/-- **Invariant measures on the `ω`-limit set of a trajectory.** Let `Φ` be a continuous semiflow
on a metric space `X` with its Borel σ-algebra, and `γ : ℝ → X` a complete trajectory of `Φ`
(`γ (s + t) = Φ t (γ s)` for all real `s` and `t ≥ 0`) whose future `γ (s)`, `s ≥ 0`, lies in a
compact set `C`. Then there is an invariant Borel probability measure `μ` of `Φ` carried by the
`ω`-limit set `{p | MapClusterPt p atTop γ}` of `γ` such that, for every bounded continuous
`g : X → ℝ` and real `c`, if `c ≤ T⁻¹ ∫_0^T g (γ s) ds` for all large `T` then `c ≤ ∫ g dμ`, and
if `T⁻¹ ∫_0^T g (γ s) ds ≤ c` for all large `T` then `∫ g dμ ≤ c`.

Source: J. Hofbauer and S. J. Schreiber, *Permanence via invasion graphs*, J. Math. Biol. 85
(2022) 54, Appendix A, proof of Lemma 2 (the forward empirical measures `η_t^+`); N. Kryloff and
N. Bogoliouboff, Ann. of Math. 38 (1937), 65–113. -/
theorem exists_mem_invariantProbabilityMeasures_omegaLimit (Φ : Flow ℝ≥0 X)
    (hγ : ∀ (s : ℝ) (t : ℝ≥0), γ (s + t) = Φ t (γ s)) {C : Set X} (hC : IsCompact C)
    (hγC : ∀ s, 0 ≤ s → γ s ∈ C) :
    ∃ μ ∈ invariantProbabilityMeasures Φ, μ {p | MapClusterPt p atTop γ} = 1 ∧
      ∀ g : X →ᵇ ℝ, (∀ c, (∀ᶠ T in atTop, c ≤ T⁻¹ * ∫ s in (0 : ℝ)..T, g (γ s)) →
          c ≤ ∫ x, g x ∂μ) ∧
        (∀ c, (∀ᶠ T in atTop, T⁻¹ * ∫ s in (0 : ℝ)..T, g (γ s) ≤ c) → ∫ x, g x ∂μ ≤ c) := by
  have hγc : Continuous γ := continuous_of_trajectory Φ hγ
  set A := {p | MapClusterPt p atTop γ} with hAdef
  have hAω : A = ω atTop (fun t (_ : Unit) => γ t) {()} := by
    ext p
    rw [mem_omegaLimit_singleton_iff_mapClusterPt]
    rfl
  have hCev : ∀ᶠ t in atTop, MapsTo (fun (_ : Unit) => γ t) {()} C := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact fun _ _ => hγC t ht
  have hAcl : IsClosed A := hAω ▸ isClosed_omegaLimit _ _ _
  have hAne : A.Nonempty := by
    rw [hAω]
    refine nonempty_omegaLimit_of_isCompact_absorbing _ _ _ hC ⟨Ici 0, Ici_mem_atTop 0, ?_⟩
      (singleton_nonempty _)
    refine closure_minimal ?_ hC.isClosed
    rintro _ ⟨t, ht, _, -, rfl⟩
    exact hγC t ht
  have happroach : Tendsto (fun s => min 1 (infDist (γ s) A)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hev := eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset atTop
      (fun t (_ : Unit) => γ t) {()} hC hCev (isOpen_thickening (δ := ε) (E := A))
      (hAω ▸ self_subset_thickening hε A)
    filter_upwards [hev] with s hs
    have hmem : γ s ∈ thickening ε A := hs rfl
    rw [mem_thickening_iff_infDist_lt hAne] at hmem
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_min zero_le_one infDist_nonneg)]
    exact (min_le_right _ _).trans_lt hmem
  have hfar := tendsto_average_atTop ((continuous_const.min
    (continuous_infDist_pt A)).comp hγc) (C := 1) (fun s => by
      change |min 1 (infDist (γ s) A)| ≤ 1
      rw [abs_of_nonneg (le_min zero_le_one infDist_nonneg)]
      exact min_le_left _ _) happroach
  obtain ⟨μ, hμ, hμA, hμg⟩ := exists_cluster_invariant Φ hγc (a := fun _ => 0)
    (b := fun T => T) (fun T => by ring) (fun _ _ s _ t => hγ s t) hC
    (fun T _ s hs => hγC s hs.1.le) hAcl hAne hfar
  exact ⟨μ, hμ, hμA, hμg⟩

/-- **Krylov–Bogolyubov theorem for semiflows.** Let `Φ` be a continuous semiflow on a metric
space `X` with its Borel σ-algebra and `C ⊆ X` a nonempty compact set with `Φ t '' C ⊆ C` for all
`t ≥ 0`. Then `Φ` has an invariant Borel probability measure `μ` with `μ C = 1`.

Source: N. Kryloff and N. Bogoliouboff, Ann. of Math. 38 (1937), 65–113 (time averages along an
orbit); the form for semiflows on compact forward-invariant sets is derived here. -/
theorem exists_mem_invariantProbabilityMeasures_of_mapsTo (Φ : Flow ℝ≥0 X) {C : Set X}
    (hC : IsCompact C) (hne : C.Nonempty) (hmaps : ∀ t, MapsTo (Φ t) C C) :
    ∃ μ ∈ invariantProbabilityMeasures Φ, μ C = 1 := by
  obtain ⟨p, hp⟩ := hne
  set γ : ℝ → X := fun s => Φ s.toNNReal p with hγdef
  have hγc : Continuous γ := Φ.continuous continuous_real_toNNReal continuous_const
  have hγC : ∀ s, γ s ∈ C := fun s => hmaps _ hp
  have hγw : ∀ T : ℝ, 0 < T → ∀ s ∈ Icc (0 : ℝ) T, ∀ t : ℝ≥0, γ (s + t) = Φ t (γ s) := by
    intro T _ s hs t
    simp only [hγdef, ← Φ.map_add]
    congr 1
    rw [Real.toNNReal_add hs.1 t.coe_nonneg, Real.toNNReal_coe, add_comm]
  have hfar : Tendsto (fun T => T⁻¹ * ∫ s in (0 : ℝ)..T, min 1 (infDist (γ s) C)) atTop
      (𝓝 0) := by
    refine tendsto_const_nhds.congr fun T => ?_
    have : ∀ s, min 1 (infDist (γ s) C) = 0 := fun s => by
      rw [infDist_zero_of_mem (hγC s), min_eq_right zero_le_one]
    simp [this]
  obtain ⟨μ, hμ, hμC, -⟩ := exists_cluster_invariant Φ hγc (a := fun _ => 0)
    (b := fun T => T) (fun T => by ring) hγw hC (fun _ _ s _ => hγC s) hC.isClosed ⟨p, hp⟩ hfar
  exact ⟨μ, hμ, hμC⟩

omit [MeasurableSpace X] [BorelSpace X] in
/-- **ω-limit sets lie in attracting closed sets.** If every neighbourhood of a closed set `Γ`
eventually contains the orbit `Φ t z`, then the `ω`-limit set of `z` lies in `Γ`.

Source: derived here. -/
theorem omegaLimit_subset_of_forall_eventually_mem (Φ : Flow ℝ≥0 X) {Γ : Set X}
    (hΓ : IsClosed Γ) {z : X} (hz : ∀ U ∈ 𝓝ˢ Γ, ∀ᶠ t in atTop, Φ t z ∈ U) :
    ω⁺ Φ {z} ⊆ Γ := by
  intro p hp
  rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hp
  by_contra hpΓ
  have hdisj : Disjoint (𝓝ˢ Γ) (𝓝 p) := disjoint_nhdsSet_nhds.2 (by rwa [hΓ.closure_eq])
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.disjoint_iff.1 hdisj
  obtain ⟨t, htU, htV⟩ := ((mapClusterPt_iff_frequently.1 hp V hV).and_eventually
    (hz U hU)).exists
  exact Set.disjoint_left.1 hUV htV htU

omit [MeasurableSpace X] [BorelSpace X] in
/-- **Attracted orbits have nonempty ω-limit sets.** If every neighbourhood of a compact set `Γ`
eventually contains the orbit `Φ t z`, then the `ω`-limit set of `z` is nonempty.

Source: derived here. -/
theorem nonempty_omegaLimit_of_forall_eventually_mem (Φ : Flow ℝ≥0 X) {Γ : Set X}
    (hΓ : IsCompact Γ) {z : X} (hz : ∀ U ∈ 𝓝ˢ Γ, ∀ᶠ t in atTop, Φ t z ∈ U) :
    (ω⁺ Φ {z}).Nonempty := by
  rcases Γ.eq_empty_or_nonempty with rfl | hne
  · have := (hz ∅ (by simp)).exists
    simp at this
  -- along integer times, the orbit comes within `1 / (k + 1)` of a point `g k` of `Γ`
  have hnear : ∀ ε > 0, ∀ᶠ k : ℕ in atTop, infDist (Φ k z) Γ < ε := fun ε hε => by
    have hU := hz _ (isOpen_thickening.mem_nhdsSet.2 (self_subset_thickening hε Γ))
    have hk : Tendsto (fun k : ℕ => (k : ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [hk.eventually hU] with k hk
    exact (mem_thickening_iff_infDist_lt hne).1 hk
  have hg : ∀ k : ℕ, ∃ g ∈ Γ, dist (Φ k z) g < infDist (Φ k z) Γ + 1 / ((k : ℝ) + 1) :=
    fun k => (infDist_lt_iff hne).1 (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
  choose g hgΓ hgd using hg
  obtain ⟨g₀, -, hg₀⟩ := hΓ.exists_mapClusterPt (f := atTop) (u := g)
    (by rw [le_principal_iff, mem_map]; exact univ_mem' hgΓ)
  -- `g₀` is a cluster point of the orbit along integer times, hence of the orbit
  have hd : Tendsto (fun k : ℕ => dist (Φ k z) (g k)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.1 (hnear (ε / 2) (half_pos hε))
    obtain ⟨K₂, hK₂⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨max K₁ K₂, fun k hk => ?_⟩
    have h1 := hK₁ k (le_of_max_le_left hk)
    have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / ((K₂ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by have := le_of_max_le_right hk; exact_mod_cast Nat.add_le_add_right this 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    linarith [hgd k]
  have hcl : MapClusterPt g₀ atTop fun k : ℕ => Φ k z := by
    rw [mapClusterPt_iff_frequently] at hg₀ ⊢
    intro V hV
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
    refine ((hg₀ _ (Metric.ball_mem_nhds g₀ (half_pos hε))).and_eventually
      ((Metric.tendsto_nhds.1 hd) (ε / 2) (half_pos hε))).mono fun k ⟨hk1, hk2⟩ => hball ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hk2
    rw [Metric.mem_ball] at hk1 ⊢
    linarith [dist_triangle (Φ k z) (g k) g₀]
  refine ⟨g₀, (mem_omegaLimit_singleton_iff_mapClusterPt _ _ _ _).2 ?_⟩
  exact hcl.of_comp tendsto_natCast_atTop_atTop

omit [BorelSpace X] in
/-- **Invariant measures are carried by attracting sets.** Let `Φ t : X → X`, `t ≥ 0`, be
measurable maps of a metric space and `Γ` a closed set such that every orbit eventually enters
every neighbourhood of `Γ`. Then every invariant probability measure `μ` of the family has
`μ Γ = 1`.

Source: derived here; this is the step of J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85
(2022) 54, Section 2, by which the invariant measures of a dissipative system live on its global
attractor. -/
theorem measure_eq_one_of_forall_eventually_mem [OpensMeasurableSpace X] {Φ : ℝ≥0 → X → X}
    {Γ : Set X} (hΓ : IsClosed Γ) (hattr : ∀ x, ∀ U ∈ 𝓝ˢ Γ, ∀ᶠ t in atTop, Φ t x ∈ U)
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : ∀ t, MeasurePreserving (Φ t) μ μ) :
    μ Γ = 1 := by
  -- every open neighbourhood of `Γ` has full measure
  have hopen : ∀ U, IsOpen U → Γ ⊆ U → μ U = 1 := by
    intro U hU hΓU
    set B : ℕ → Set X := fun N => ⋂ n ≥ N, Φ n ⁻¹' U with hB
    have hBmono : Monotone B := fun N M hNM x hx =>
      mem_iInter₂.2 fun n hn => mem_iInter₂.1 hx n (le_trans hNM hn)
    have hBun : ⋃ N, B N = univ := by
      refine eq_univ_of_forall fun x => ?_
      have hev := hattr x U (hU.mem_nhdsSet.2 hΓU)
      obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 hev
      obtain ⟨N, hN⟩ := exists_nat_ge (T : ℝ)
      refine mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn => hT _ ?_⟩
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
      exact hN.trans (by exact_mod_cast hn)
    have hlim := tendsto_measure_iUnion_atTop (μ := μ) hBmono
    rw [hBun, measure_univ] at hlim
    have hle : ∀ N, μ (B N) ≤ μ U := fun N => by
      calc μ (B N) ≤ μ (Φ N ⁻¹' U) := measure_mono fun x hx => mem_iInter₂.1 hx N le_rfl
        _ = μ U := (hμ N).measure_preimage hU.measurableSet.nullMeasurableSet
    exact le_antisymm prob_le_one (le_of_tendsto' hlim hle)
  rcases Γ.eq_empty_or_nonempty with rfl | hne
  · -- an empty attracting set forces the space to be empty
    have hU := hopen ∅ isOpen_empty subset_rfl
    simp at hU
  have hcompl : Γᶜ ⊆ ⋃ k : ℕ, (thickening (1 / ((k : ℝ) + 1)) Γ)ᶜ := by
    intro x hx
    have hpos : 0 < infDist x Γ := (hΓ.notMem_iff_infDist_pos hne).1 hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
    refine mem_iUnion.2 ⟨k, fun hmem => ?_⟩
    rw [mem_thickening_iff_infDist_lt hne] at hmem
    linarith
  have hnull : μ Γᶜ = 0 := by
    refine measure_mono_null hcompl (measure_iUnion_null fun k => ?_)
    have h1 := hopen _ isOpen_thickening
      (self_subset_thickening (δ := 1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat Γ)
    rw [prob_compl_eq_zero_iff isOpen_thickening.measurableSet]
    exact h1
  rwa [prob_compl_eq_zero_iff hΓ.measurableSet] at hnull

omit [MetricSpace X] [BorelSpace X] in
/-- **Integrable coboundaries have integral zero.** Let `T` preserve a finite measure `μ` and let
`φ : X → ℝ` be measurable with `φ ∘ T - φ` integrable. Then `∫ (φ (T x) - φ x) dμ = 0`; `φ` itself
need not be integrable.

Source: derived here (truncate `φ` at levels `± M`, use the invariance of the bounded truncations
and dominated convergence, the truncation being `1`-Lipschitz); it replaces the Birkhoff and
Poincaré recurrence argument in the proof of J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85
(2022) 54, Lemma 1. -/
theorem integral_comp_sub_eq_zero {T : X → X} {μ : Measure X} [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {φ : X → ℝ} (hφ : Measurable φ)
    (hint : Integrable (fun x => φ (T x) - φ x) μ) : ∫ x, (φ (T x) - φ x) ∂μ = 0 := by
  set clip : ℕ → ℝ → ℝ := fun M y => max (min (M : ℝ) y) (-(M : ℝ)) with hclip
  have hclip_meas : ∀ M, Measurable fun x => clip M (φ x) := fun M =>
    (measurable_const.min hφ).max measurable_const
  have hclip_bdd : ∀ M y, |clip M y| ≤ M := fun M y => by
    rw [abs_le]
    constructor
    · exact le_max_right _ _
    · exact max_le (min_le_left _ _) (by linarith [(M.cast_nonneg : (0 : ℝ) ≤ M)])
  have hclip_int : ∀ M, Integrable (fun x => clip M (φ x)) μ := fun M =>
    (integrable_const (M : ℝ)).mono' (hclip_meas M).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hclip_bdd M _)
  have hclip_int' : ∀ M, Integrable (fun x => clip M (φ (T x))) μ := fun M =>
    (integrable_const (M : ℝ)).mono' ((hclip_meas M).comp hT.measurable).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hclip_bdd M _)
  have hzero : ∀ M, ∫ x, (clip M (φ (T x)) - clip M (φ x)) ∂μ = 0 := fun M => by
    rw [integral_sub (hclip_int' M) (hclip_int M), sub_eq_zero]
    have := integral_map (μ := μ) hT.measurable.aemeasurable
      (hclip_meas M).aestronglyMeasurable
    rw [hT.map_eq] at this
    exact this.symm
  have hlip : ∀ M a b, |clip M a - clip M b| ≤ |a - b| := fun M a b =>
    (abs_max_sub_max_le_abs _ _ _).trans <| by
      simpa using abs_min_sub_min_le_max (M : ℝ) a (M : ℝ) b
  have hlim : Tendsto (fun M : ℕ => ∫ x, (clip M (φ (T x)) - clip M (φ x)) ∂μ) atTop
      (𝓝 (∫ x, (φ (T x) - φ x) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |φ (T x) - φ x|)
      (fun M => ((hclip_int' M).sub (hclip_int M)).aestronglyMeasurable) hint.abs
      (fun M => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hlip M _ _)
      (ae_of_all _ fun x => ?_)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (max |φ (T x)| |φ x|)
    filter_upwards [eventually_ge_atTop N] with M hM
    have hM' : max |φ (T x)| |φ x| ≤ M := hN.trans (by exact_mod_cast hM)
    have hc : ∀ y : ℝ, |y| ≤ (M : ℝ) → clip M y = y := fun y hy => by
      rw [abs_le] at hy
      simp only [hclip]
      rw [min_eq_right hy.2, max_eq_left hy.1]
    rw [hc _ ((le_max_left _ _).trans hM'), hc _ ((le_max_right _ _).trans hM')]
  rw [← tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun M => (hzero M).symm)]

end MathlibExt.Dynamics.Ergodic
