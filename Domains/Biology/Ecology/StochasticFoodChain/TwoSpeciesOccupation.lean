/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.StochasticFoodChain.Model
public import Mathlib
import all Domains.Biology.Ecology.StochasticFoodChain.BrownianGrowth

/-!
# Two species: occupation limits and the prey-only stationary law

For the two-species chain, almost-sure weak limits of the occupation measures: to `δ₀` when the
prey cannot invade, and, when the prey invades but the predator does not, to the law `π` of
`(G, 0)` with `G = (s ∫₀^∞ e^{-(c v + W v)} dv)⁻¹`, which is the unique invariant law on the
prey face. The proof synchronizes the prey reciprocal with the prey-only process driven by the
same noise and uses a strong law for window functionals of the Brownian increments.
-/

@[expose] public section

open Domains.Biology.Ecology.StochasticFoodChain

/-!
# Two-species food chain: pathwise layer

Coefficient algebra for `n = 2`, the occupation-measure integral, deterministic Cesàro lemmas,
and the pathwise prey identity `exp (s ∫₀ᵗ X₀) = 1 + s ∫₀ᵗ X₀ exp (s ∫₀ᵘ X₀) du`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
open WantedExt.Biology.StochasticFoodChainWanted

/-! ### Coefficient algebra for two species -/

section Coefficients

variable (a : Coefficients 2) (Γ : Matrix (Fin 2) (Fin 2) ℝ)

lemma logDrift_zero (x : State 2) :
    logDrift a Γ x 0 = preyGrowth a Γ - a.attack 0 * x 1 - a.selfLimitation * x 0 := by
  simp [logDrift, correctedGrowth, coordinate]
  ring

lemma logDrift_one (x : State 2) :
    logDrift a Γ x 1 = -predatorDeath a Γ 1 + a.efficiency 1 * x 0 := by
  simp [logDrift, correctedGrowth, coordinate]

lemma invasion_one : invasion a Γ 1 = preyGrowth a Γ := by simp [invasion]

lemma equilibrium_one_zero (hs : a.selfLimitation ≠ 0) :
    equilibrium a Γ 1 0 = preyGrowth a Γ / a.selfLimitation := by
  have hM : equilibriumMatrix a 1 = Matrix.of (fun _ _ => a.selfLimitation) := by
    ext i j
    fin_cases i; fin_cases j
    simp [equilibriumMatrix]
  have hinv : (equilibriumMatrix a 1)⁻¹ = Matrix.of (fun _ _ => a.selfLimitation⁻¹) := by
    rw [hM]
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, hs]
  simp [equilibrium, coordinate, hinv, Matrix.mulVec, dotProduct, correctedGrowth]
  ring

lemma invasion_two (hs : a.selfLimitation ≠ 0) :
    invasion a Γ 2 = -predatorDeath a Γ 1 +
      a.efficiency 1 * (preyGrowth a Γ / a.selfLimitation) := by
  simp only [invasion, show (2 : ℕ) ≠ 1 by norm_num, ite_false]
  rw [show (2 : ℕ) - 1 = 1 from rfl, show (2 : ℕ) - 2 = 0 from rfl, equilibrium_one_zero a Γ hs]
  simp [coordinate]

lemma predatorDeath_pos (ha : a.Positive) : 0 < predatorDeath a Γ 1 := by
  have h1 : 0 < a.rates 1 := ha.2.1 1
  have h2 : 0 ≤ noiseVariance Γ 1 := by
    simp only [noiseVariance, coordinate, WantedExt.Biology.StochasticFoodChainWanted.covariance,
      show (1 : ℕ) < 2 by norm_num, dite_true]
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => by
      simp only [Matrix.transpose_apply]; exact mul_self_nonneg _
  simp only [predatorDeath, coordinate, show (1 : ℕ) < 2 by norm_num, dite_true]
  have : (⟨1, by norm_num⟩ : Fin 2) = 1 := rfl
  rw [this]
  linarith

end Coefficients

/-! ### Occupation measures as Cesàro averages -/

/- Cesàro average of a real function over `[0, t]`. -/
noncomputable def cesaro (g : ℝ → ℝ) (t : ℝ) : ℝ := t⁻¹ * ∫ u in (0 : ℝ)..t, g u

lemma integral_occupationMeasure {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → State n → Ω → State n} {x : State n} {ω : Ω}
    (hc : Continuous (fun t => X t x ω)) (f : State n →ᵇ ℝ) {t : ℝ≥0} (ht : 0 < t) :
    ∫ y, f y ∂occupationMeasure X x ω t = cesaro (fun u => f (X u.toNNReal x ω)) t := by
  have hmeas : Measurable (fun s : ℝ => X s.toNNReal x ω) :=
    (hc.comp continuous_real_toNNReal).measurable
  have ht' : (0 : ℝ) < t := ht
  rw [occupationMeasure, integral_map hmeas.aemeasurable f.continuous.aestronglyMeasurable,
    integral_smul_measure, cesaro, intervalIntegral.integral_of_le ht'.le, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal ht'.le, smul_eq_mul]

/- From convergence of Cesàro averages along real times to convergence of the occupation
integrals along `ℝ≥0`. -/
lemma tendsto_occupation_of_cesaro {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → State n → Ω → State n} {x : State n} {ω : Ω}
    (hc : Continuous (fun t => X t x ω)) (f : State n →ᵇ ℝ) {L : ℝ}
    (h : Tendsto (cesaro (fun u => f (X u.toNNReal x ω))) atTop (𝓝 L)) :
    Tendsto (fun t => ∫ y, f y ∂occupationMeasure X x ω t) atTop (𝓝 L) := by
  have h' : Tendsto (fun t : ℝ≥0 => cesaro (fun u => f (X u.toNNReal x ω)) t) atTop (𝓝 L) :=
    h.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
  exact (integral_occupationMeasure hc f ht).symm

/-! ### Deterministic Cesàro lemmas -/

lemma intervalIntegrable_of_continuous {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable g volume a b := hg.intervalIntegrable a b

/- Cesàro averages of a function that is eventually small are eventually small. -/
lemma cesaro_abs_le_of_eventually {g : ℝ → ℝ} (hg : Continuous g) {T η : ℝ} (hT : 0 ≤ T)
    (hη : 0 ≤ η) (hb : ∀ u, T ≤ u → |g u| ≤ η) {t : ℝ} (ht : T ≤ t) (ht0 : 0 < t) :
    |cesaro g t| ≤ t⁻¹ * (∫ u in (0 : ℝ)..T, |g u|) + η := by
  have hsplit : ∫ u in (0 : ℝ)..t, g u = (∫ u in (0 : ℝ)..T, g u) + ∫ u in T..t, g u :=
    (intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)).symm
  have h1 : |∫ u in (0 : ℝ)..T, g u| ≤ ∫ u in (0 : ℝ)..T, |g u| :=
    intervalIntegral.abs_integral_le_integral_abs hT
  have h2 : |∫ u in T..t, g u| ≤ η * (t - T) := by
    calc |∫ u in T..t, g u| ≤ ∫ u in T..t, |g u| := intervalIntegral.abs_integral_le_integral_abs ht
      _ ≤ ∫ u in T..t, η := by
          apply intervalIntegral.integral_mono_on ht (hg.abs.intervalIntegrable _ _)
            intervalIntegrable_const
          intro u hu
          exact hb u hu.1
      _ = η * (t - T) := by simp [mul_comm]
  rw [cesaro, abs_mul, abs_of_pos (inv_pos.2 ht0), hsplit]
  have hti : 0 < t⁻¹ := inv_pos.2 ht0
  calc t⁻¹ * |(∫ u in (0 : ℝ)..T, g u) + ∫ u in T..t, g u|
      ≤ t⁻¹ * ((∫ u in (0 : ℝ)..T, |g u|) + η * (t - T)) := by
        gcongr
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ t⁻¹ * (∫ u in (0 : ℝ)..T, |g u|) + η := by
        rw [mul_add]
        gcongr
        rw [← mul_assoc, mul_comm t⁻¹ η, mul_assoc]
        calc η * (t⁻¹ * (t - T)) ≤ η * 1 := by
              gcongr
              rw [inv_mul_le_iff₀ ht0]
              linarith
          _ = η := mul_one η

/- Cesàro averages are linear. -/
lemma cesaro_sub {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) (t : ℝ) :
    cesaro (fun u => g u - h u) t = cesaro g t - cesaro h t := by
  simp only [cesaro]
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hh.intervalIntegrable _ _)]
  ring

lemma cesaro_const (L : ℝ) {t : ℝ} (ht : 0 < t) : cesaro (fun _ => L) t = L := by
  simp [cesaro]
  field_simp

lemma cesaro_mono {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    (hgh : ∀ u, 0 ≤ u → g u ≤ h u)
    {t : ℝ} (ht : 0 ≤ t) : cesaro g t ≤ cesaro h t := by
  simp only [cesaro]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht (hg.intervalIntegrable _ _)
      (hh.intervalIntegrable _ _) fun u hu => hgh u hu.1) (inv_nonneg.2 ht)

/- A function tending to zero has Cesàro averages tending to zero. -/
lemma tendsto_cesaro_of_tendsto_zero {g : ℝ → ℝ} (hg : Continuous g)
    (h : Tendsto g atTop (𝓝 0)) : Tendsto (cesaro g) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 h (ε / 2) (by linarith)
  set T' := max T 0
  set C := ∫ u in (0 : ℝ)..T', |g u|
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg (le_max_right _ _) fun u _ => abs_nonneg _
  refine ⟨max (T' + 1) (2 * C / ε + 1), fun t ht => ?_⟩
  have htT : T' + 1 ≤ t := le_trans (le_max_left _ _) ht
  have htC : 2 * C / ε + 1 ≤ t := le_trans (le_max_right _ _) ht
  have ht0 : 0 < t := by linarith [le_max_right T 0]
  have hb : ∀ u, T' ≤ u → |g u| ≤ ε / 2 := fun u hu => by
    have := hT u (le_trans (le_max_left _ _) hu)
    rw [Real.dist_eq, sub_zero] at this
    exact this.le
  have key : |cesaro g t| ≤ t⁻¹ * C + ε / 2 :=
    cesaro_abs_le_of_eventually hg (le_max_right _ _) (by linarith) hb (by linarith) ht0
  rw [Real.dist_eq, sub_zero]
  have : t⁻¹ * C < ε / 2 := by
    rw [inv_mul_lt_iff₀ ht0]
    have : 2 * C / ε < t := by linarith
    rw [div_lt_iff₀ hε] at this
    linarith
  linarith

/- **Transfer of occupation limits along asymptotically close paths.** If the Cesàro averages
of `f ∘ y` converge to `∫ f dπ` for every bounded continuous `f`, and `x` is eventually close to
`y` whenever `y` is bounded, then the same holds for `x`. -/
lemma tendsto_cesaro_transfer {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {x y : ℝ → E} (hx : Continuous x) (hy : Continuous y) (π : Measure E) [IsProbabilityMeasure π]
    (hlim : ∀ f : E →ᵇ ℝ, Tendsto (cesaro (fun u => f (y u))) atTop (𝓝 (∫ z, f z ∂π)))
    (hclose : ∀ R ε : ℝ, 0 < ε → ∀ᶠ u in atTop, ‖y u‖ ≤ R → ‖x u - y u‖ ≤ ε) :
    ∀ f : E →ᵇ ℝ, Tendsto (cesaro (fun u => f (x u))) atTop (𝓝 (∫ z, f z ∂π)) := by
  intro f
  -- It suffices that the Cesàro averages of `f ∘ x - f ∘ y` tend to zero.
  suffices hdiff : Tendsto (cesaro (fun u => f (x u) - f (y u))) atTop (𝓝 0) by
    have := (hlim f).add hdiff
    rw [add_zero] at this
    refine this.congr' (Eventually.of_forall fun t => ?_)
    have := cesaro_sub (f.continuous.comp hx) (f.continuous.comp hy) t
    simp only [Function.comp_def] at this
    change cesaro _ t + cesaro _ t = _
    rw [this]
    ring
  rw [Metric.tendsto_atTop]
  intro η hη
  set M := ‖f‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg f
  set κ := η / (4 * (2 * M + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  -- tightness of `π`
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ (π (Metric.closedBall 0 R)ᶜ).toReal ≤ κ := by
    have hmono : Monotone (fun n : ℕ => Metric.closedBall (0 : E) n) := fun m n hmn =>
      Metric.closedBall_subset_closedBall (by exact_mod_cast hmn)
    have hU : (⋃ n : ℕ, Metric.closedBall (0 : E) n) = univ := by
      refine Set.eq_univ_of_forall fun z => ?_
      obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
      exact Set.mem_iUnion.2 ⟨n, by rw [Metric.mem_closedBall, dist_zero_right]; exact hn⟩
    have ht := tendsto_measure_iUnion_atTop (μ := π) hmono
    rw [hU, measure_univ] at ht
    have ht' : Tendsto (fun n : ℕ => (π (Metric.closedBall (0 : E) n)ᶜ).toReal) atTop (𝓝 0) := by
      have : (fun n : ℕ => (π (Metric.closedBall (0 : E) n)ᶜ).toReal) =
          fun n : ℕ => 1 - (π (Metric.closedBall (0 : E) n)).toReal := by
        funext n
        rw [measure_compl measurableSet_closedBall (measure_ne_top _ _), measure_univ,
          ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
      rw [this]
      have h1 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
      have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
      simpa using h2
    obtain ⟨n, hn⟩ := (ht'.eventually (ge_mem_nhds hκ0)).exists
    exact ⟨n, n.cast_nonneg, hn⟩
  -- cutoff
  set χ : E → ℝ := fun z => min 1 (max 0 (‖z‖ - R)) with hχ
  have hχc : Continuous χ := continuous_const.min (continuous_const.max (continuous_norm.sub
    continuous_const))
  have hχ0 : ∀ z, 0 ≤ χ z := fun z => le_min zero_le_one (le_max_left _ _)
  have hχ1 : ∀ z, χ z ≤ 1 := fun z => min_le_left _ _
  have hχR : ∀ z, R + 1 ≤ ‖z‖ → χ z = 1 := fun z hz => by
    simp only [hχ]
    rw [min_eq_left]
    exact le_max_of_le_right (by linarith)
  have hχball : ∀ z, ‖z‖ ≤ R → χ z = 0 := fun z hz => by
    simp only [hχ]
    rw [max_eq_left (by linarith), min_eq_right zero_le_one]
  let χb : E →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨χ, hχc⟩ 1 fun z w => by
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    have := hχ0 z; have := hχ1 z; have := hχ0 w; have := hχ1 w
    rw [abs_le]; constructor <;> linarith
  have hχint : ∫ z, χ z ∂π ≤ κ := by
    calc ∫ z, χ z ∂π ≤ ∫ z, (Metric.closedBall (0 : E) R)ᶜ.indicator (fun _ => (1 : ℝ)) z ∂π := by
          apply integral_mono (χb.integrable π)
          · exact (integrable_const 1).indicator measurableSet_closedBall.compl
          intro z
          by_cases hz : z ∈ Metric.closedBall (0 : E) R
          · rw [Set.indicator_of_notMem (by simpa using hz)]
            rw [Metric.mem_closedBall, dist_zero_right] at hz
            exact (hχball z hz).le
          · rw [Set.indicator_of_mem (by simpa using hz)]
            exact hχ1 z
      _ = (π (Metric.closedBall 0 R)ᶜ).toReal := by
          rw [integral_indicator measurableSet_closedBall.compl]
          simp [Measure.real]
      _ ≤ κ := hR
  -- uniform continuity of `f` on a compact ball
  have hK : IsCompact (Metric.closedBall (0 : E) (R + 2)) := isCompact_closedBall _ _
  have huc := hK.uniformContinuousOn_of_continuous f.continuous.continuousOn
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc κ hκ0
  set δ' := min (δ / 2) 1
  have hδ'0 : 0 < δ' := lt_min (by linarith) one_pos
  obtain ⟨T₁, hT₁⟩ := (eventually_atTop.1 (hclose (R + 1) δ' hδ'0))
  -- pointwise bound for large times
  have hpt : ∀ u, T₁ ≤ u → |f (x u) - f (y u)| ≤ κ + 2 * M * χ (y u) := by
    intro u hu
    by_cases hyu : ‖y u‖ ≤ R + 1
    · have hxy := hT₁ u hu hyu
      have hyK : y u ∈ Metric.closedBall (0 : E) (R + 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hxK : x u ∈ Metric.closedBall (0 : E) (R + 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have : ‖x u‖ ≤ ‖x u - y u‖ + ‖y u‖ := by
          have := norm_add_le (x u - y u) (y u); simpa using this
        have : δ' ≤ 1 := min_le_right _ _
        linarith
      have hd : dist (x u) (y u) < δ := by
        rw [dist_eq_norm]
        have : δ' ≤ δ / 2 := min_le_left _ _
        linarith
      have := hδ (x u) hxK (y u) hyK hd
      rw [Real.dist_eq] at this
      have : 0 ≤ 2 * M * χ (y u) := by have := hχ0 (y u); positivity
      linarith
    · push Not at hyu
      rw [hχR (y u) hyu.le]
      have h1 : |f (x u) - f (y u)| ≤ 2 * M := by
        have := f.dist_le_two_norm (x u) (y u)
        rwa [Real.dist_eq] at this
      linarith
  -- Cesàro of the cutoff along `y`
  have hχlim := hlim χb
  have hχlim' : ∀ᶠ t in atTop, cesaro (fun u => χ (y u)) t ≤ 2 * κ := by
    have : ∫ z, χb z ∂π < 2 * κ := by
      have : ∫ z, χb z ∂π = ∫ z, χ z ∂π := rfl
      rw [this]; linarith
    exact (hχlim.eventually (gt_mem_nhds this)).mono fun t ht => ht.le
  set T₂ := max T₁ 0
  set g : ℝ → ℝ := fun u => f (x u) - f (y u)
  have hgc : Continuous g := (f.continuous.comp hx).sub (f.continuous.comp hy)
  set C := ∫ u in (0 : ℝ)..T₂, |g u|
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg (le_max_right _ _) fun u _ => abs_nonneg _
  obtain ⟨T₃, hT₃⟩ := eventually_atTop.1 hχlim'
  refine ⟨max (max (T₂ + 1) T₃) (4 * C / η + 1), fun t ht => ?_⟩
  have htT2 : T₂ + 1 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have htT3 : T₃ ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have htC : 4 * C / η + 1 ≤ t := le_trans (le_max_right _ _) ht
  have ht0 : 0 < t := by linarith [le_max_right T₁ 0]
  rw [Real.dist_eq, sub_zero]
  -- split the integral at `T₂`
  have hsplit : ∫ u in (0 : ℝ)..t, g u = (∫ u in (0 : ℝ)..T₂, g u) + ∫ u in T₂..t, g u :=
    (intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable _ _)
      (hgc.intervalIntegrable _ _)).symm
  have hT2le : T₂ ≤ t := by linarith
  have h1 : |∫ u in (0 : ℝ)..T₂, g u| ≤ C := intervalIntegral.abs_integral_le_integral_abs
    (le_max_right _ _)
  have hχyc : Continuous (fun u => χ (y u)) := hχc.comp hy
  have h2 : |∫ u in T₂..t, g u| ≤ κ * t + 2 * M * ∫ u in (0 : ℝ)..t, χ (y u) := by
    calc |∫ u in T₂..t, g u| ≤ ∫ u in T₂..t, |g u| :=
          intervalIntegral.abs_integral_le_integral_abs hT2le
      _ ≤ ∫ u in T₂..t, (κ + 2 * M * χ (y u)) := by
          apply intervalIntegral.integral_mono_on hT2le (hgc.abs.intervalIntegrable _ _)
            ((continuous_const.add (continuous_const.mul hχyc)).intervalIntegrable _ _)
          intro u hu
          exact hpt u (le_trans (le_max_left _ _) hu.1)
      _ = κ * (t - T₂) + 2 * M * ∫ u in T₂..t, χ (y u) := by
          rw [intervalIntegral.integral_add (f := fun _ => κ) (g := fun u => 2 * M * χ (y u))
            intervalIntegrable_const ((continuous_const.mul hχyc).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul]
          simp [mul_comm]
      _ ≤ κ * t + 2 * M * ∫ u in (0 : ℝ)..t, χ (y u) := by
          have hT20 : 0 ≤ T₂ := le_max_right _ _
          have hle : ∫ u in T₂..t, χ (y u) ≤ ∫ u in (0 : ℝ)..t, χ (y u) := by
            have := intervalIntegral.integral_add_adjacent_intervals
              (hχyc.intervalIntegrable (μ := volume) 0 T₂) (hχyc.intervalIntegrable
                  (μ := volume) T₂ t)
            have h0 : 0 ≤ ∫ u in (0 : ℝ)..T₂, χ (y u) :=
              intervalIntegral.integral_nonneg hT20 fun u _ => hχ0 _
            linarith
          have : κ * (t - T₂) ≤ κ * t := by nlinarith
          nlinarith
  have hcχ : t⁻¹ * ∫ u in (0 : ℝ)..t, χ (y u) ≤ 2 * κ := hT₃ t htT3
  have hti : 0 < t⁻¹ := inv_pos.2 ht0
  have hCt : t⁻¹ * C < η / 4 := by
    rw [inv_mul_lt_iff₀ ht0]
    have : 4 * C / η < t := by linarith
    rw [div_lt_iff₀ hη] at this
    linarith
  have hsum : |cesaro g t| ≤ t⁻¹ * C + κ + 2 * M * (2 * κ) := by
    rw [cesaro, abs_mul, abs_of_pos hti, hsplit]
    calc t⁻¹ * |(∫ u in (0 : ℝ)..T₂, g u) + ∫ u in T₂..t, g u|
        ≤ t⁻¹ * (C + (κ * t + 2 * M * ∫ u in (0 : ℝ)..t, χ (y u))) := by
          gcongr
          exact (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = t⁻¹ * C + κ + 2 * M * (t⁻¹ * ∫ u in (0 : ℝ)..t, χ (y u)) := by
          field_simp
          ring
      _ ≤ t⁻¹ * C + κ + 2 * M * (2 * κ) := by gcongr
  have hκη : κ + 2 * M * (2 * κ) ≤ η / 2 := by
    have : κ * (4 * (2 * M + 1)) = η := by
      rw [hκ]; field_simp
    nlinarith
  change |cesaro g t| < η
  linarith

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/-!
# Two-species food chain: pathwise prey identity, predator decay, regime (i)
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
open WantedExt.Biology.StochasticFoodChainWanted

/-! ### Calculus -/

lemma continuous_primitive' {p : ℝ → ℝ} (hp : Continuous p) :
    Continuous (fun t => ∫ u in (0 : ℝ)..t, p u) :=
  intervalIntegral.continuous_primitive (fun _ _ => hp.intervalIntegrable _ _) 0

/- `exp (s ∫₀ᵗ p) = 1 + ∫₀ᵗ s p(u) exp (s ∫₀ᵘ p) du`. -/
lemma exp_integral_eq {p : ℝ → ℝ} (hp : Continuous p) (s t : ℝ) :
    Real.exp (s * ∫ u in (0 : ℝ)..t, p u) =
      1 + ∫ u in (0 : ℝ)..t, s * p u * Real.exp (s * ∫ v in (0 : ℝ)..u, p v) := by
  have hI := continuous_primitive' hp
  have hderiv : ∀ x, HasDerivAt (fun t => Real.exp (s * ∫ u in (0 : ℝ)..t, p u))
      (s * p x * Real.exp (s * ∫ u in (0 : ℝ)..x, p u)) x := by
    intro x
    have h1 : HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, p u) (p x) x :=
      (hp.integral_hasStrictDerivAt 0 x).hasDerivAt
    have := (h1.const_mul s).exp
    convert this using 1
    ring
  have hcont : Continuous (fun x => s * p x * Real.exp (s * ∫ u in (0 : ℝ)..x, p u)) :=
    (continuous_const.mul hp).mul (Real.continuous_exp.comp (continuous_const.mul hI))
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (hcont.intervalIntegrable 0 t)
  rw [this]
  simp

/- If `p e^{s I} ≤ K` on `[0, t]` then `e^{s I(t)} ≤ 1 + s t K`. -/
lemma exp_integral_le {p : ℝ → ℝ} (hp : Continuous p) {s t K : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hK : ∀ u, 0 ≤ u → u ≤ t → p u * Real.exp (s * ∫ v in (0 : ℝ)..u, p v) ≤ K) :
    Real.exp (s * ∫ u in (0 : ℝ)..t, p u) ≤ 1 + s * t * K := by
  rw [exp_integral_eq hp]
  have hI := continuous_primitive' hp
  have hcont : Continuous (fun x => s * p x * Real.exp (s * ∫ u in (0 : ℝ)..x, p u)) :=
    (continuous_const.mul hp).mul (Real.continuous_exp.comp (continuous_const.mul hI))
  have : ∫ u in (0 : ℝ)..t, s * p u * Real.exp (s * ∫ v in (0 : ℝ)..u, p v) ≤
      ∫ u in (0 : ℝ)..t, s * K := by
    apply intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable _ _)
      intervalIntegrable_const
    intro u hu
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK u hu.1 hu.2) hs
  have h2 : ∫ u in (0 : ℝ)..t, s * K = s * t * K := by simp; ring
  linarith

/- Logarithmic growth bound: if `s I(t) ≤ log (1 + s t A e^{(κ+ε) t})` eventually for every
`ε > 0`, then `I(t) ≤ (κ/s + ε) t` eventually for every `ε > 0`. -/
lemma eventually_le_of_log_bound {I : ℝ → ℝ} {s A κ : ℝ} (hs : 0 < s) (hA : 0 ≤ A) (hκ : 0 ≤ κ)
    (hb : ∀ ε > 0, ∀ᶠ t in atTop, s * I t ≤ Real.log (1 + s * t * A * Real.exp ((κ + ε) * t))) :
    ∀ ε > 0, ∀ᶠ t in atTop, I t ≤ (κ / s + ε) * t := by
  intro ε hε
  set ε₁ := s * ε / 3 with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have hlog := Real.isLittleO_log_id_atTop.def hε₁0
  have hconst : ∀ᶠ t : ℝ in atTop, Real.log (1 + s * A) ≤ ε₁ * t := by
    filter_upwards [eventually_ge_atTop (Real.log (1 + s * A) / ε₁)] with t ht
    have := (div_le_iff₀ hε₁0).1 ht
    linarith [mul_comm t ε₁]
  filter_upwards [hb ε₁ hε₁0, hlog, hconst, eventually_ge_atTop (1 : ℝ)] with t h1 h2 h3 h4
  have ht0 : 0 < t := by linarith
  simp only [Real.norm_eq_abs, id] at h2
  have hexp1 : 1 ≤ Real.exp ((κ + ε₁) * t) := Real.one_le_exp (by positivity)
  have hpos : 0 < 1 + s * A := by positivity
  have hle : 1 + s * t * A * Real.exp ((κ + ε₁) * t) ≤
      (1 + s * A) * t * Real.exp ((κ + ε₁) * t) := by
    have : 1 ≤ t * Real.exp ((κ + ε₁) * t) := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg hs.le hA) (le_of_lt ht0)]
  have hpos2 : 0 < 1 + s * t * A * Real.exp ((κ + ε₁) * t) := by positivity
  have hlogle := Real.log_le_log hpos2 hle
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hpos.ne' ht0.ne',
    Real.log_exp] at hlogle
  have habs : Real.log t ≤ ε₁ * t := by
    have := le_abs_self (Real.log t)
    rw [abs_of_pos ht0] at h2
    linarith
  have key : s * I t ≤ (κ + 3 * ε₁) * t := by nlinarith
  rw [show (κ / s + ε) * t = (κ + 3 * ε₁) * t / s by rw [hε₁]; field_simp]
  rw [le_div_iff₀ hs]
  linarith

/- From `∀ᶠ t : ℝ≥0` growth bounds to real-time growth bounds. -/
lemma growth_real {e : ℝ≥0 → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ≥0, u ≤ t → |e u| ≤ ε * t) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, ∀ u : ℝ, 0 ≤ u → u ≤ t → |e u.toNNReal| ≤ ε * t := by
  intro ε hε
  filter_upwards [tendsto_real_toNNReal_atTop.eventually (h ε hε), eventually_ge_atTop 0]
    with t ht ht0 u hu0 hut
  have := ht u.toNNReal (Real.toNNReal_le_toNNReal hut)
  rwa [Real.coe_toNNReal _ ht0] at this

/- An eventually exponentially small nonnegative continuous function has a convergent
integral and tends to zero. -/
lemma tendsto_integral_of_exp_bound {q : ℝ → ℝ} (hq : Continuous q) (hq0 : ∀ u, 0 ≤ u → 0 ≤ q u)
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hb : ∀ᶠ t in atTop, q t ≤ C * Real.exp (-r * t)) :
    (∃ J : ℝ, Tendsto (fun t => ∫ u in (0 : ℝ)..t, q u) atTop (𝓝 J) ∧
      ∀ t, 0 ≤ t → ∫ u in (0 : ℝ)..t, q u ≤ J) ∧ Tendsto q atTop (𝓝 0) := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hb
  set T := max T₀ 0
  have hT0 : 0 ≤ T := le_max_right _ _
  have hmono : MonotoneOn (fun t => ∫ u in (0 : ℝ)..t, q u) (Ici 0) := by
    intro t₁ ht₁ t₂ ht₂ h12
    simp only
    have := intervalIntegral.integral_add_adjacent_intervals (hq.intervalIntegrable (μ := volume)
      0 t₁) (hq.intervalIntegrable t₁ t₂)
    have h0 : 0 ≤ ∫ u in t₁..t₂, q u :=
      intervalIntegral.integral_nonneg h12 fun u hu => hq0 u (le_trans ht₁ hu.1)
    linarith
  -- an upper bound
  set B := (∫ u in (0 : ℝ)..T, q u) + C / r
  have hbound : ∀ t, 0 ≤ t → ∫ u in (0 : ℝ)..t, q u ≤ B := by
    intro t ht
    rcases le_total t T with htT | hTt
    · have := hmono ht hT0 htT
      have : 0 ≤ C / r := div_nonneg hC hr.le
      simp only at *
      linarith
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hq.intervalIntegrable (μ := volume) 0 T) (hq.intervalIntegrable T t)
      have hF : ∀ x ∈ uIcc T t, HasDerivAt (fun u => -(C / r) * Real.exp (-r * u))
          (C * Real.exp (-r * x)) x := by
        intro x _
        have := ((hasDerivAt_id' x).const_mul (-r)).exp.const_mul (-(C / r))
        convert this using 1
        field_simp
      have hcexp : Continuous (fun x => C * Real.exp (-r * x)) := by fun_prop
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcexp.intervalIntegrable _ _)
      have h2 : ∫ u in T..t, q u ≤ ∫ u in T..t, C * Real.exp (-r * u) :=
        intervalIntegral.integral_mono_on hTt (hq.intervalIntegrable _ _)
          (hcexp.intervalIntegrable _ _) fun u hu => hT₀ u (le_trans (le_max_left _ _) hu.1)
      have h3 : ∫ u in T..t, C * Real.exp (-r * u) ≤ C / r := by
        rw [hint]
        have e1 : 0 ≤ C / r * Real.exp (-r * t) := by positivity
        have e2 : Real.exp (-r * T) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        have e3 : C / r * Real.exp (-r * T) ≤ C / r := by
          have : 0 ≤ C / r := div_nonneg hC hr.le
          nlinarith
        simp only [neg_mul] at *
        linarith
      linarith
  have hbdd : BddAbove ((fun t => ∫ u in (0 : ℝ)..t, q u) '' Ici 0) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hbound t ht
  refine ⟨⟨⨆ t : Ici (0 : ℝ), ∫ u in (0 : ℝ)..(t : ℝ), q u, ?_, ?_⟩, ?_⟩
  · have hm : Monotone (fun t : Ici (0 : ℝ) => ∫ u in (0 : ℝ)..(t : ℝ), q u) :=
      fun t₁ t₂ h => hmono t₁.2 t₂.2 h
    have hbdd' : BddAbove (range fun t : Ici (0 : ℝ) => ∫ u in (0 : ℝ)..(t : ℝ), q u) := by
      refine ⟨B, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact hbound t t.2
    have := tendsto_atTop_ciSup hm hbdd'
    have hmap : Tendsto (fun t : ℝ => (⟨max t 0, Set.mem_Ici.2 (le_max_right _ _)⟩ : Ici
        (0 : ℝ))) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨b, fun t ht => ?_⟩
      change (b : ℝ) ≤ max t 0
      exact le_trans ht (le_max_left _ _)
    refine (this.comp hmap).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp [max_eq_left ht]
  · intro t ht
    have hbdd' : BddAbove (range fun t : Ici (0 : ℝ) => ∫ u in (0 : ℝ)..(t : ℝ), q u) := by
      refine ⟨B, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact hbound t t.2
    exact le_ciSup hbdd' (⟨t, ht⟩ : Ici (0 : ℝ))
  · have hexp : Tendsto (fun t => C * Real.exp (-r * t)) atTop (𝓝 0) := by
      have : Tendsto (fun t => Real.exp (-r * t)) atTop (𝓝 0) := by
        have := Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop hr)
        refine this.congr fun t => ?_
        simp [neg_mul]
      simpa using this.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ hb
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact hq0 t ht

/-! ### Solution paths -/

variable {a : Coefficients 2} {Γ : Matrix (Fin 2) (Fin 2) ℝ}

/- The pathwise solution properties that `IsFoodChain` gives for one outcome, with the
noise `e k t = ∑ l, Γ l k * B l t ω`. -/
structure GoodPath (a : Coefficients 2) (Γ : Matrix (Fin 2) (Fin 2) ℝ) (x : State 2)
    (e : Fin 2 → ℝ≥0 → ℝ) (y : ℝ≥0 → State 2) : Prop where
  cont : Continuous y
  init : y 0 = x
  zero : ∀ t k, x k = 0 → y t k = 0
  pos : ∀ t k, 0 < x k → 0 < y t k
  log_eq : ∀ t k, 0 < x k → Real.log (y t k) = Real.log (x k) +
      (∫ s in (0 : ℝ)..(t : ℝ), logDrift a Γ (y s.toNNReal) k) + e k t

/- The noise of the model, `E_k(t) = ∑ l, Γ l k * B l t`. -/
def noiseOf {Ω : Type*} (Γ : Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 2 → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Fin 2 → ℝ≥0 → ℝ := fun k t => ∑ l : Fin 2, Γ l k * B l t ω

lemma ae_goodPath {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Fin 2 → ℝ≥0 → Ω → ℝ}
    {X : ℝ≥0 → State 2 → Ω → State 2} (hX : IsFoodChain P a Γ B X) {x : State 2}
    (hx : x ∈ closedOrthant 2) :
    ∀ᵐ ω ∂P, GoodPath a Γ x (noiseOf Γ B ω) (fun t => X t x ω) := by
  filter_upwards [hX.2.2 x hx] with ω h
  exact ⟨h.1, h.2.1, fun t k hk => (h.2.2 t k).1 hk, fun t k hk => ((h.2.2 t k).2 hk).1,
    fun t k hk => ((h.2.2 t k).2 hk).2⟩

/- The path on real times. -/
def rpath (y : ℝ≥0 → State 2) : ℝ → State 2 := fun u => y u.toNNReal

lemma continuous_rpath {y : ℝ≥0 → State 2} (hy : Continuous y) : Continuous (rpath y) :=
  hy.comp continuous_real_toNNReal

lemma continuous_rpath_apply {y : ℝ≥0 → State 2} (hy : Continuous y) (k : Fin 2) :
    Continuous (fun u => rpath y u k) :=
  (continuous_apply k).comp (continuous_rpath hy)

namespace GoodPath

variable {x : State 2} {e : Fin 2 → ℝ≥0 → ℝ} {y : ℝ≥0 → State 2}

lemma integral_logDrift_zero (hy : GoodPath a Γ x e y) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, logDrift a Γ (y s.toNNReal) 0 =
      preyGrowth a Γ * t - a.attack 0 * (∫ u in (0 : ℝ)..t, rpath y u 1) -
        a.selfLimitation * ∫ u in (0 : ℝ)..t, rpath y u 0 := by
  have h0 := continuous_rpath_apply hy.cont 0
  have h1 := continuous_rpath_apply hy.cont 1
  simp_rw [logDrift_zero]
  change ∫ s in (0 : ℝ)..t, (preyGrowth a Γ - a.attack 0 * rpath y s 1 -
    a.selfLimitation * rpath y s 0) = _
  rw [intervalIntegral.integral_sub (f := fun s => preyGrowth a Γ - a.attack 0 * rpath y s 1)
      (g := fun s => a.selfLimitation * rpath y s 0)
      ((continuous_const.sub (continuous_const.mul h1)).intervalIntegrable _ _)
      ((continuous_const.mul h0).intervalIntegrable _ _),
    intervalIntegral.integral_sub (f := fun _ => preyGrowth a Γ)
      (g := fun s => a.attack 0 * rpath y s 1) intervalIntegrable_const
      ((continuous_const.mul h1).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp
  ring

lemma integral_logDrift_one (hy : GoodPath a Γ x e y) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, logDrift a Γ (y s.toNNReal) 1 =
      -predatorDeath a Γ 1 * t + a.efficiency 1 * ∫ u in (0 : ℝ)..t, rpath y u 0 := by
  have h0 := continuous_rpath_apply hy.cont 0
  simp_rw [logDrift_one]
  change ∫ s in (0 : ℝ)..t, (-predatorDeath a Γ 1 + a.efficiency 1 * rpath y s 0) = _
  rw [intervalIntegral.integral_add (f := fun _ => -predatorDeath a Γ 1)
      (g := fun s => a.efficiency 1 * rpath y s 0) intervalIntegrable_const
      ((continuous_const.mul h0).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  simp
  ring

/- `X₀(t) e^{s ∫₀ᵗ X₀} = x₀ e^{ct - α ∫₀ᵗ X₁ + E₀(t)}`. -/
lemma prey_mul_exp (hy : GoodPath a Γ x e y) (hx0 : 0 < x 0) {t : ℝ} (ht : 0 ≤ t) :
    rpath y t 0 * Real.exp (a.selfLimitation * ∫ u in (0 : ℝ)..t, rpath y u 0) =
      x 0 * Real.exp (preyGrowth a Γ * t - a.attack 0 * (∫ u in (0 : ℝ)..t, rpath y u 1) +
        e 0 t.toNNReal) := by
  have hpos := hy.pos t.toNNReal 0 hx0
  have hlog := hy.log_eq t.toNNReal 0 hx0
  rw [Real.coe_toNNReal _ ht, integral_logDrift_zero hy] at hlog
  have : rpath y t 0 = Real.exp (Real.log (x 0) + (preyGrowth a Γ * t -
      a.attack 0 * (∫ u in (0 : ℝ)..t, rpath y u 1) -
      a.selfLimitation * ∫ u in (0 : ℝ)..t, rpath y u 0) + e 0 t.toNNReal) := by
    rw [← hlog, Real.exp_log hpos]
    rfl
  rw [this, ← Real.exp_add, ← Real.exp_log hx0, ← Real.exp_add, Real.exp_log hx0]
  congr 1
  ring

/- `log X₁(t) = log x₁ - d t + e ∫₀ᵗ X₀ + E₁(t)`. -/
lemma predator_log (hy : GoodPath a Γ x e y) (hx1 : 0 < x 1) {t : ℝ} (ht : 0 ≤ t) :
    Real.log (rpath y t 1) = Real.log (x 1) - predatorDeath a Γ 1 * t +
      a.efficiency 1 * (∫ u in (0 : ℝ)..t, rpath y u 0) + e 1 t.toNNReal := by
  have hlog := hy.log_eq t.toNNReal 1 hx1
  rw [Real.coe_toNNReal _ ht, integral_logDrift_one hy] at hlog
  change Real.log (rpath y t 1) = _ at hlog
  rw [hlog]
  ring

lemma rpath_pos (hy : GoodPath a Γ x e y) {k : Fin 2} (hk : 0 < x k) (u : ℝ) :
    0 < rpath y u k := hy.pos _ k hk

lemma integral_nonneg_of_pos (hy : GoodPath a Γ x e y) {k : Fin 2} (hk : 0 < x k) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ ∫ u in (0 : ℝ)..t, rpath y u k :=
  intervalIntegral.integral_nonneg ht fun u _ => (hy.rpath_pos hk u).le

/- The upper bound `s ∫₀ᵗ X₀ ≤ log (1 + s t x₀ e^{(c⁺ + ε) t})` for large `t`, using sublinear
growth of the noise. -/
lemma log_bound (hy : GoodPath a Γ x e y) (ha : a.Positive) (hx0 : 0 < x 0) (hx1 : 0 ≤ x 1)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, ∀ u : ℝ, 0 ≤ u → u ≤ t → |e 0 u.toNNReal| ≤ ε * t)
    {κ : ℝ} (hκ : 0 ≤ κ) (hcκ : preyGrowth a Γ ≤ κ) :
    ∀ ε > 0, ∀ᶠ t in atTop, a.selfLimitation * (∫ u in (0 : ℝ)..t, rpath y u 0) ≤
      Real.log (1 + a.selfLimitation * t * x 0 * Real.exp ((κ + ε) * t)) := by
  intro ε hε
  have hs : 0 < a.selfLimitation := ha.1
  have hα : 0 < a.attack 0 := ha.2.2.2.1 0 (by norm_num)
  have h0 := continuous_rpath_apply hy.cont 0
  filter_upwards [he ε hε, eventually_ge_atTop 0] with t ht ht0
  have hJ : ∀ u, 0 ≤ u → 0 ≤ ∫ v in (0 : ℝ)..u, rpath y v 1 := by
    intro u hu
    refine intervalIntegral.integral_nonneg hu fun v _ => ?_
    rcases hx1.lt_or_eq with h | h
    · exact (hy.rpath_pos h v).le
    · exact (hy.zero _ 1 h.symm).ge
  have hK : ∀ u, 0 ≤ u → u ≤ t → rpath y u 0 * Real.exp (a.selfLimitation *
      ∫ v in (0 : ℝ)..u, rpath y v 0) ≤ x 0 * Real.exp ((κ + ε) * t) := by
    intro u hu0 hut
    rw [hy.prey_mul_exp hx0 hu0]
    gcongr
    have h1 := hJ u hu0
    have h2 := ht u hu0 hut
    have h3 : e 0 u.toNNReal ≤ ε * t := (le_abs_self _).trans h2
    have h4 : preyGrowth a Γ * u ≤ κ * t := by
      rcases le_total 0 (preyGrowth a Γ) with hc | hc
      · calc preyGrowth a Γ * u ≤ κ * u := by gcongr
          _ ≤ κ * t := by gcongr
      · nlinarith
    nlinarith
  have := exp_integral_le h0 hs.le ht0 hK
  have hpos : 0 < 1 + a.selfLimitation * t * (x 0 * Real.exp ((κ + ε) * t)) := by positivity
  rw [← Real.log_exp (a.selfLimitation * ∫ u in (0 : ℝ)..t, rpath y u 0)]
  rw [show a.selfLimitation * t * x 0 * Real.exp ((κ + ε) * t) =
    a.selfLimitation * t * (x 0 * Real.exp ((κ + ε) * t)) by ring]
  exact Real.log_le_log (Real.exp_pos _) this

/- Eventual linear upper bound for the prey integral. -/
lemma prey_integral_le (hy : GoodPath a Γ x e y) (ha : a.Positive) (hx0 : 0 < x 0)
    (hx1 : 0 ≤ x 1)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, ∀ u : ℝ, 0 ≤ u → u ≤ t → |e 0 u.toNNReal| ≤ ε * t)
    {κ : ℝ} (hκ : 0 ≤ κ) (hcκ : preyGrowth a Γ ≤ κ) :
    ∀ ε > 0, ∀ᶠ t in atTop, ∫ u in (0 : ℝ)..t, rpath y u 0 ≤ (κ / a.selfLimitation + ε) * t :=
  eventually_le_of_log_bound ha.1 hx0.le hκ (hy.log_bound ha hx0 hx1 he hκ hcκ)

/- Exponential decay of the predator when `-d + e κ / s < 0`. -/
lemma predator_exp_bound (hy : GoodPath a Γ x e y) (ha : a.Positive) (hx0 : 0 < x 0)
    (hx1 : 0 < x 1)
    (he0 : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, ∀ u : ℝ, 0 ≤ u → u ≤ t → |e 0 u.toNNReal| ≤ ε * t)
    (he1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, ∀ u : ℝ, 0 ≤ u → u ≤ t → |e 1 u.toNNReal| ≤ ε * t)
    {κ : ℝ} (hκ : 0 ≤ κ) (hcκ : preyGrowth a Γ ≤ κ)
    (hlam : -predatorDeath a Γ 1 + a.efficiency 1 * (κ / a.selfLimitation) < 0) :
    ∀ᶠ t in atTop, rpath y t 1 ≤ x 1 * Real.exp (-(-(-predatorDeath a Γ 1 +
      a.efficiency 1 * (κ / a.selfLimitation)) / 2) * t) := by
  set lam := -predatorDeath a Γ 1 + a.efficiency 1 * (κ / a.selfLimitation) with hlam
  have he : 0 < a.efficiency 1 := ha.2.2.1 1 (by norm_num)
  set ε := -lam / (4 * (a.efficiency 1 + 1)) with hε
  have hε0 : 0 < ε := by
    rw [hε]; apply div_pos (by linarith); positivity
  filter_upwards [hy.prey_integral_le ha hx0 hx1.le he0 hκ hcκ ε hε0, he1 ε hε0,
    eventually_ge_atTop 0] with t h1 h2 h3
  have hlog := hy.predator_log hx1 h3
  have hE1 : e 1 t.toNNReal ≤ ε * t := (le_abs_self _).trans (h2 t h3 le_rfl)
  have hpos := hy.rpath_pos hx1 t
  rw [← Real.exp_log hpos, ← Real.exp_log hx1, ← Real.exp_add]
  apply Real.exp_le_exp.2
  rw [hlog]
  have key : a.efficiency 1 * ε * t + ε * t ≤ -lam / 4 * t := by
    have : a.efficiency 1 * ε + ε = -lam / 4 := by
      rw [hε]; field_simp; ring
    nlinarith
  have : a.efficiency 1 * (∫ u in (0 : ℝ)..t, rpath y u 0) ≤
      a.efficiency 1 * ((κ / a.selfLimitation + ε) * t) := by gcongr
  nlinarith

end GoodPath

/-! ### Regime (i): extinction of both species in time average -/

/- Deterministic step for regime (i). -/
lemma tendsto_cesaro_dirac {z : ℝ → State 2} (hz : Continuous z)
    (hnn : ∀ u k, 0 ≤ z u k)
    (h0 : Tendsto (cesaro (fun u => z u 0)) atTop (𝓝 0))
    (h1 : Tendsto (cesaro (fun u => z u 1)) atTop (𝓝 0)) (f : State 2 →ᵇ ℝ) :
    Tendsto (cesaro (fun u => f (z u))) atTop (𝓝 (f 0)) := by
  have hz0 : Continuous (fun u => z u 0) := (continuous_apply 0).comp hz
  have hz1 : Continuous (fun u => z u 1) := (continuous_apply 1).comp hz
  have hfz : Continuous (fun u => f (z u)) := f.continuous.comp hz
  suffices h : Tendsto (cesaro (fun u => f (z u) - f 0)) atTop (𝓝 0) by
    have := h.add (tendsto_const_nhds (x := f 0))
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [cesaro_sub hfz continuous_const, cesaro_const _ ht]
    ring
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.1 f.continuous.continuousAt (η / 2) (by linarith)
  set M := ‖f‖
  have hM0 : 0 ≤ M := norm_nonneg f
  set K := 2 * M / δ with hK
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ u, |f (z u) - f 0| ≤ η / 2 + K * (z u 0 + z u 1) := by
    intro u
    by_cases hd : dist (z u) 0 < δ
    · have := hδ hd
      rw [Real.dist_eq] at this
      have : 0 ≤ K * (z u 0 + z u 1) := mul_nonneg hK0 (add_nonneg (hnn u 0) (hnn u 1))
      linarith
    · push Not at hd
      have h2M : |f (z u) - f 0| ≤ 2 * M := by
        have := f.dist_le_two_norm (z u) 0; rwa [Real.dist_eq] at this
      have hnorm : dist (z u) 0 ≤ z u 0 + z u 1 := by
        rw [dist_zero_right, pi_norm_le_iff_of_nonneg (add_nonneg (hnn u 0) (hnn u 1))]
        intro k
        fin_cases k
        · simp [Real.norm_eq_abs, abs_of_nonneg (hnn u 0), hnn u 1]
        · simp [Real.norm_eq_abs, abs_of_nonneg (hnn u 1), hnn u 0]
      have : 2 * M ≤ K * (z u 0 + z u 1) := by
        rw [hK, div_mul_eq_mul_div, le_div_iff₀ hδ0]
        nlinarith
      linarith
  have hsum : Tendsto (cesaro (fun u => z u 0 + z u 1)) atTop (𝓝 0) := by
    have := h0.add h1
    rw [add_zero] at this
    refine this.congr' (Eventually.of_forall fun t => ?_)
    simp only [cesaro]
    rw [intervalIntegral.integral_add (f := fun u => z u 0) (g := fun u => z u 1)
      (hz0.intervalIntegrable _ _) (hz1.intervalIntegrable _ _)]
    ring
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hsum (η / (4 * (K + 1))) (by positivity)
  refine ⟨max T 1, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith [le_max_right T 1]
  have hc := hT t (le_trans (le_max_left _ _) ht)
  rw [Real.dist_eq, sub_zero] at hc
  rw [Real.dist_eq, sub_zero]
  have hle : |cesaro (fun u => f (z u) - f 0) t| ≤
      cesaro (fun u => η / 2 + K * (z u 0 + z u 1)) t := by
    rw [cesaro, abs_mul, abs_of_pos (inv_pos.2 ht0)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 ht0).le
    refine (intervalIntegral.abs_integral_le_integral_abs ht0.le).trans ?_
    exact intervalIntegral.integral_mono_on ht0.le
        ((hfz.sub continuous_const).abs.intervalIntegrable
      _ _) ((continuous_const.add (continuous_const.mul (hz0.add hz1))).intervalIntegrable _ _)
      fun u _ => hpt u
  have heq : cesaro (fun u => η / 2 + K * (z u 0 + z u 1)) t =
      η / 2 + K * cesaro (fun u => z u 0 + z u 1) t := by
    simp only [cesaro]
    rw [intervalIntegral.integral_add (f := fun _ => η / 2) (g := fun u => K * (z u 0 + z u 1))
      intervalIntegrable_const ((continuous_const.mul (hz0.add hz1)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    simp
    field_simp
  rw [heq] at hle
  have : K * cesaro (fun u => z u 0 + z u 1) t < η / 2 := by
    have habs := (le_abs_self (cesaro (fun u => z u 0 + z u 1) t)).trans hc.le
    calc K * cesaro (fun u => z u 0 + z u 1) t ≤ K * (η / (4 * (K + 1))) := by gcongr
      _ < η / 2 := by
        rw [mul_div_assoc']
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
  linarith

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/-!
# Regime (i)
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
open WantedExt.Biology.StochasticFoodChainWanted

variable {a : Coefficients 2} {Γ : Matrix (Fin 2) (Fin 2) ℝ}

/- Sublinear growth of the noise, a.s., in real time. -/
lemma ae_growth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin 2 → ℝ≥0 → Ω → ℝ} (hB : ∀ k, IsBrownianReal (B k) P) :
    ∀ᵐ ω ∂P, ∀ k : Fin 2, ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, ∀ u : ℝ, 0 ≤ u → u ≤ t →
      |noiseOf Γ B ω k u.toNNReal| ≤ ε * t := by
  have h := ae_all_iff.2 fun k : Fin 2 => BrownianGrowth.ae_eventually_abs_sum_le hB
    (fun l => Γ l k)
  filter_upwards [h] with ω hω k
  exact growth_real (hω k)

/- Cesàro averages of a nonnegative function whose integral is eventually `≤ ε t` for every
`ε > 0` tend to zero. -/
lemma tendsto_cesaro_zero_of_le {g : ℝ → ℝ} (hg0 : ∀ u, 0 ≤ g u)
    (h : ∀ ε > 0, ∀ᶠ t in atTop, ∫ u in (0 : ℝ)..t, g u ≤ ε * t) :
    Tendsto (cesaro g) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h (ε / 2) (by linarith))
  refine ⟨max T 1, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith [le_max_right T 1]
  have h1 := hT t (le_trans (le_max_left _ _) ht)
  have h2 : 0 ≤ ∫ u in (0 : ℝ)..t, g u := intervalIntegral.integral_nonneg ht0.le fun u _ => hg0 u
  rw [Real.dist_eq, sub_zero, cesaro, abs_of_nonneg (mul_nonneg (inv_pos.2 ht0).le h2)]
  rw [inv_mul_lt_iff₀ ht0]
  nlinarith

/- **Regime (i).** If `invasion a Γ 1 ≤ 0`, the occupation measures of every interior path
converge a.s. to the Dirac mass at `0`. -/
theorem regime_i {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a : Coefficients 2) (ha : a.Positive) (Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ k, IsBrownianReal (B k) P)
    (X : ℝ≥0 → State 2 → Ω → State 2) (hX : IsFoodChain P a Γ B X)
    (h1 : invasion a Γ 1 ≤ 0) :
    ∀ x ∈ openOrthant 2, ∀ᵐ ω ∂P, OccupationConverges X x ω (Measure.dirac 0) := by
  intro x hx
  have hxc : x ∈ closedOrthant 2 := fun k => (hx k).le
  filter_upwards [ae_goodPath hX hxc, ae_growth (Γ := Γ) hB] with ω hy hg
  have hc : preyGrowth a Γ ≤ 0 := by rwa [invasion_one] at h1
  have hx0 : 0 < x 0 := hx 0
  have hx1 : 0 < x 1 := hx 1
  -- prey
  have hprey : Tendsto (cesaro (fun u => rpath (fun t => X t x ω) u 0)) atTop (𝓝 0) := by
    apply tendsto_cesaro_zero_of_le (fun u => (hy.rpath_pos hx0 u).le)
    intro ε hε
    filter_upwards [hy.prey_integral_le ha hx0 hx1.le (hg 0) le_rfl hc ε hε] with t ht
    simpa using ht
  -- predator
  have hd := predatorDeath_pos a Γ ha
  have hlam : -predatorDeath a Γ 1 + a.efficiency 1 * (0 / a.selfLimitation) < 0 := by
    simp; linarith
  have hexp := hy.predator_exp_bound ha hx0 hx1 (hg 0) (hg 1) le_rfl hc hlam
  have hq := continuous_rpath_apply hy.cont 1
  obtain ⟨⟨J, -, hJ⟩, -⟩ := tendsto_integral_of_exp_bound hq
    (fun u _ => (hy.rpath_pos hx1 u).le) hx1.le (by simp; linarith) hexp
  have hpred : Tendsto (cesaro (fun u => rpath (fun t => X t x ω) u 1)) atTop (𝓝 0) := by
    apply tendsto_cesaro_zero_of_le (fun u => (hy.rpath_pos hx1 u).le)
    intro ε hε
    filter_upwards [eventually_ge_atTop (J / ε), eventually_ge_atTop 0] with t ht ht0
    have := hJ t ht0
    rw [div_le_iff₀ hε] at ht
    linarith
  intro f
  have hz := continuous_rpath hy.cont
  have hnn : ∀ u k, 0 ≤ rpath (fun t => X t x ω) u k := fun u k => (hy.rpath_pos (hx k) u).le
  have := tendsto_cesaro_dirac hz hnn hprey hpred f
  rw [integral_dirac]
  exact tendsto_occupation_of_cesaro hy.cont f this

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/-!
# Regime (ii): synchronization of interior paths with face paths, and the reduction of the
`n = 2` regime-(ii) clause to an occupation limit and invariance on the face.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
open WantedExt.Biology.StochasticFoodChainWanted

/-! ### An abstract ratio lemma -/

lemma tendsto_ratio_integral {k m : ℝ → ℝ} (hk : Continuous k) (hk0 : ∀ u, 0 ≤ u → 0 ≤ k u)
    (hm : Continuous m) (hmanti : ∀ u v, 0 ≤ u → u ≤ v → m v ≤ m u) {mi : ℝ} (hmi : 0 < mi)
    (hmlim : Tendsto m atTop (𝓝 mi))
    (hK : Tendsto (fun t => ∫ u in (0 : ℝ)..t, k u) atTop atTop) :
    Tendsto (fun t => m t * (1 + ∫ u in (0 : ℝ)..t, k u) / (1 + ∫ u in (0 : ℝ)..t, k u * m u))
      atTop (𝓝 1) := by
  set K : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, k u with hKdef
  set Km : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, k u * m u with hKmdef
  have hkm : Continuous (fun u => k u * m u) := hk.mul hm
  have hmge : ∀ u, 0 ≤ u → mi ≤ m u := by
    intro u hu
    refine le_of_tendsto hmlim ?_
    filter_upwards [eventually_ge_atTop u] with v hv
    exact hmanti u v hu hv
  have hmpos : ∀ u, 0 ≤ u → 0 < m u := fun u hu => lt_of_lt_of_le hmi (hmge u hu)
  have hK0 : ∀ t, 0 ≤ t → 0 ≤ K t := fun t ht =>
    intervalIntegral.integral_nonneg ht fun u hu => hk0 u hu.1
  have hKm_lower : ∀ t, 0 ≤ t → m t * K t ≤ Km t := by
    intro t ht
    have h : ∫ u in (0 : ℝ)..t, m t * k u ≤ ∫ u in (0 : ℝ)..t, k u * m u := by
      refine intervalIntegral.integral_mono_on (f := fun u => m t * k u)
        (g := fun u => k u * m u) ht
        ((continuous_const.mul hk).intervalIntegrable _ _) (hkm.intervalIntegrable _ _) ?_
      intro u hu
      rw [mul_comm (m t)]
      exact mul_le_mul_of_nonneg_left (hmanti u t hu.1 hu.2) (hk0 u hu.1)
    rw [intervalIntegral.integral_const_mul] at h
    exact h
  have hKm0 : ∀ t, 0 ≤ t → 0 ≤ Km t := fun t ht =>
    (mul_nonneg (hmpos t ht).le (hK0 t ht)).trans (hKm_lower t ht)
  rw [tendsto_order]
  constructor
  · -- lower bound
    intro b hb
    by_cases hb0 : b ≤ 0
    · filter_upwards [eventually_ge_atTop 0] with t ht
      have : 0 < m t * (1 + K t) / (1 + Km t) := by
        have := hmpos t ht; have := hK0 t ht; have := hKm0 t ht; positivity
      linarith
    push Not at hb0
    -- choose `η` with `b < 1 / (1 + 2 η)`
    set η : ℝ := (1 - b) / (4 * b) with hη
    have hη0 : 0 < η := by rw [hη]; apply div_pos <;> linarith
    have hbη : b * (1 + 2 * η) < 1 := by
      rw [hη]; field_simp; nlinarith
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hmlim.eventually (gt_mem_nhds
      (show mi < mi * (1 + η) by nlinarith)))
    set T := max T₀ 0
    have hT0 : 0 ≤ T := le_max_right _ _
    have hmT : m T < mi * (1 + η) := hT₀ T (le_max_left _ _)
    set C := 1 + Km T
    have hC : 0 < C := by have := hKm0 T hT0; positivity
    have hKm_upper : ∀ t, T ≤ t → Km t ≤ Km T + m T * K t := by
      intro t ht
      have hsplit : Km t = Km T + ∫ u in T..t, k u * m u :=
        (intervalIntegral.integral_add_adjacent_intervals (hkm.intervalIntegrable _ _)
          (hkm.intervalIntegrable _ _)).symm
      have h2 : ∫ u in T..t, k u * m u ≤ ∫ u in T..t, k u * m T :=
        intervalIntegral.integral_mono_on ht (hkm.intervalIntegrable _ _)
          ((hk.mul continuous_const).intervalIntegrable _ _) fun u hu =>
            mul_le_mul_of_nonneg_left (hmanti T u hT0 hu.1) (hk0 u (le_trans hT0 hu.1))
      have h3 : ∫ u in T..t, k u * m T ≤ m T * K t := by
        rw [intervalIntegral.integral_mul_const, mul_comm]
        gcongr
        · exact (hmpos T hT0).le
        · have hs := intervalIntegral.integral_add_adjacent_intervals
            (hk.intervalIntegrable (μ := volume) 0 T) (hk.intervalIntegrable T t)
          have : 0 ≤ ∫ u in (0 : ℝ)..T, k u :=
            intervalIntegral.integral_nonneg hT0 fun u hu => hk0 u hu.1
          change ∫ u in T..t, k u ≤ ∫ u in (0 : ℝ)..t, k u
          linarith
      linarith
    -- eventually `K t` is large
    set Mbig : ℝ := C * (1 + 2 * η) / (mi * η) with hMbig
    filter_upwards [hK.eventually (eventually_ge_atTop Mbig), eventually_ge_atTop T] with t hKt hTt
    have ht0 : 0 ≤ t := le_trans hT0 hTt
    have hKt0 : 0 ≤ K t := hK0 t ht0
    have hmt := hmge t ht0
    have hup := hKm_upper t hTt
    have hden : 0 < 1 + Km t := by have := hKm0 t ht0; positivity
    rw [lt_div_iff₀ hden]
    -- `b (1 + Km t) ≤ b (C + m T K) < mi K ≤ m t (1 + K)`
    have hKbig : C * (1 + 2 * η) ≤ mi * η * K t := by
      have h := hKt
      change Mbig ≤ K t at h
      rw [hMbig, div_le_iff₀ (by positivity)] at h
      linarith
    have h1 : b * (1 + Km t) ≤ b * (C + m T * K t) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      change 1 + Km t ≤ 1 + Km T + m T * K t
      linarith
    have h2 : b * (C + m T * K t) < mi * K t := by
      have hmTK : m T * K t ≤ mi * (1 + η) * K t := by
        exact mul_le_mul_of_nonneg_right hmT.le hKt0
      have : b * (C + mi * (1 + η) * K t) < mi * K t := by
        have hKpos : 0 < K t := by
          have : 0 < C * (1 + 2 * η) := by positivity
          by_contra hcon
          push Not at hcon
          have : mi * η * K t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hcon
          linarith
        -- `b C ≤ b mi η K / (1 + 2η)` and `b mi (1 + η) K + b mi η K/(1+2η) < mi K`
        have hbC : b * C * (1 + 2 * η) ≤ b * (mi * η * K t) := by
          have := mul_le_mul_of_nonneg_left hKbig (by linarith : (0 : ℝ) ≤ b)
          linarith
        have key : b * (1 + 2 * η) * (C + mi * (1 + η) * K t) < (1 + 2 * η) * (mi * K t) := by
          have e1 : b * (1 + 2 * η) * (C + mi * (1 + η) * K t) =
              b * C * (1 + 2 * η) + b * (1 + 2 * η) * (mi * (1 + η) * K t) := by ring
          rw [e1]
          have e2 : b * (mi * η * K t) + b * (1 + 2 * η) * (mi * (1 + η) * K t) <
              (1 + 2 * η) * (mi * K t) := by
            have : b * (1 + 2 * η) < 1 := hbη
            have hmK : 0 < mi * K t := mul_pos hmi hKpos
            nlinarith [mul_pos hmK hη0]
          linarith
        have h12 : 0 < 1 + 2 * η := by positivity
        have key' : (1 + 2 * η) * (b * (C + mi * (1 + η) * K t)) < (1 + 2 * η) * (mi * K t) := by
          linarith [key]
        exact lt_of_mul_lt_mul_left key' h12.le
      nlinarith [mul_le_mul_of_nonneg_left hmTK (by linarith : (0 : ℝ) ≤ b)]
    have h3 : mi * K t ≤ m t * (1 + K t) := by nlinarith
    linarith
  · -- upper bound
    intro b hb
    have hm0 : ∀ t, 0 ≤ t → m t ≤ m 0 := fun t ht => hmanti 0 t le_rfl ht
    set Mbig : ℝ := (m 0 + 1) / (mi * (b - 1)) with hMbig
    filter_upwards [hK.eventually (eventually_ge_atTop Mbig), eventually_ge_atTop 0] with t hKt ht0
    have hKt0 : 0 ≤ K t := hK0 t ht0
    have hmt := hmge t ht0
    have hmt0 := hm0 t ht0
    have hden : 0 < 1 + Km t := by have := hKm0 t ht0; positivity
    rw [div_lt_iff₀ hden]
    have hlow := hKm_lower t ht0
    have hKbig : m 0 + 1 ≤ mi * (b - 1) * K t := by
      have h := hKt
      change Mbig ≤ K t at h
      rw [hMbig, div_le_iff₀ (by nlinarith)] at h
      linarith
    -- `m (1 + K) = m + m K ≤ m 0 + m K < b (1 + m K) ≤ b (1 + Km)`
    have h1 : m t * (1 + K t) ≤ m 0 + m t * K t := by nlinarith
    have h2 : m 0 + m t * K t < b * (1 + m t * K t) := by
      have : (b - 1) * (m t * K t) ≥ (b - 1) * (mi * K t) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact mul_le_mul_of_nonneg_right hmt hKt0
      nlinarith
    have h3 : b * (1 + m t * K t) ≤ b * (1 + Km t) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      linarith
    linarith

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/-!
# Regime (ii): interior paths, uniqueness, and the reduction to the face
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
open WantedExt.Biology.StochasticFoodChainWanted

variable {a : Coefficients 2} {Γ : Matrix (Fin 2) (Fin 2) ℝ}

/- The face start with the same prey coordinate. -/
def faceStart (x : State 2) : State 2 := ![x 0, 0]

@[simp] lemma faceStart_zero (x : State 2) : faceStart x 0 = x 0 := rfl
@[simp] lemma faceStart_one (x : State 2) : faceStart x 1 = 0 := rfl

lemma faceStart_mem_face {x : State 2} (hx : 0 < x 0) : faceStart x ∈ face 2 1 := by
  intro k
  fin_cases k
  · exact ⟨fun _ => hx, fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd h (by norm_num), fun _ => rfl⟩

lemma face_mem_closedOrthant {y : State 2} (hy : y ∈ face 2 1) : y ∈ closedOrthant 2 := by
  intro k
  fin_cases k
  · exact ((hy 0).1 (by norm_num)).le
  · exact ((hy 1).2 (by norm_num)).ge

lemma face_zero_pos {y : State 2} (hy : y ∈ face 2 1) : 0 < y 0 := (hy 0).1 (by norm_num)
lemma face_one_eq {y : State 2} (hy : y ∈ face 2 1) : y 1 = 0 := (hy 1).2 (by norm_num)

/- Cesàro form of an occupation limit. -/
lemma cesaro_of_occupation {Ω : Type*} [MeasurableSpace Ω] {X : ℝ≥0 → State 2 → Ω → State 2}
    {x : State 2} {ω : Ω} (hc : Continuous (fun t => X t x ω)) (f : State 2 →ᵇ ℝ) {L : ℝ}
    (h : Tendsto (fun t => ∫ y, f y ∂occupationMeasure X x ω t) atTop (𝓝 L)) :
    Tendsto (cesaro (fun u => f (X u.toNNReal x ω))) atTop (𝓝 L) := by
  refine (h.comp tendsto_real_toNNReal_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Function.comp_apply]
  rw [integral_occupationMeasure hc f (Real.toNNReal_pos.2 ht), Real.coe_toNNReal _ ht.le]

/- **Synchronization.** In regime (ii), an interior path and the face path from the same prey
coordinate, driven by the same noise, become close whenever the face path is bounded. -/
lemma sync_interior_face (ha : a.Positive) (h1 : 0 < preyGrowth a Γ)
    (h2 : -predatorDeath a Γ 1 + a.efficiency 1 * (preyGrowth a Γ / a.selfLimitation) < 0)
    {x : State 2} (hx : x ∈ openOrthant 2) {y z : ℝ≥0 → State 2} {e : Fin 2 → ℝ≥0 → ℝ}
    (hy : GoodPath a Γ x e y) (hz : GoodPath a Γ (faceStart x) e z)
    (he : ∀ k : Fin 2, ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, ∀ u : ℝ, 0 ≤ u → u ≤ t →
      |e k u.toNNReal| ≤ ε * t) :
    ∀ R ε : ℝ, 0 < ε → ∀ᶠ u in atTop, ‖rpath z u‖ ≤ R → ‖rpath y u - rpath z u‖ ≤ ε := by
  have hx0 : 0 < x 0 := hx 0
  have hx1 : 0 < x 1 := hx 1
  have hz0 : 0 < faceStart x 0 := hx0
  set s := a.selfLimitation with hs_def
  have hs : 0 < s := ha.1
  set α := a.attack 0 with hα_def
  have hα : 0 < α := ha.2.2.2.1 0 (by norm_num)
  set c := preyGrowth a Γ with hc_def
  set p : ℝ → ℝ := fun u => rpath y u 0 with hp_def
  set q : ℝ → ℝ := fun u => rpath y u 1 with hq_def
  set pz : ℝ → ℝ := fun u => rpath z u 0 with hpz_def
  have hpc : Continuous p := continuous_rpath_apply hy.cont 0
  have hqc : Continuous q := continuous_rpath_apply hy.cont 1
  have hpzc : Continuous pz := continuous_rpath_apply hz.cont 0
  set I : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, p u with hI_def
  set Iz : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, pz u with hIz_def
  set J : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, q u with hJ_def
  have hIc : Continuous I := continuous_primitive' hpc
  have hIzc : Continuous Iz := continuous_primitive' hpzc
  have hJc : Continuous J := continuous_primitive' hqc
  have hzq : ∀ u, rpath z u 1 = 0 := fun u => hz.zero _ 1 rfl
  have hJz : ∀ t, ∫ u in (0 : ℝ)..t, rpath z u 1 = 0 := fun t => by simp [hzq]
  -- the two prey identities
  have hpe : ∀ u, 0 ≤ u → p u * Real.exp (s * I u) =
      x 0 * Real.exp (c * u - α * J u + e 0 u.toNNReal) := fun u hu => hy.prey_mul_exp hx0 hu
  have hpze : ∀ u, 0 ≤ u → pz u * Real.exp (s * Iz u) = x 0 * Real.exp
      (c * u + e 0 u.toNNReal) := by
    intro u hu
    have := hz.prey_mul_exp hz0 hu
    rw [hJz, mul_zero, sub_zero] at this
    exact this
  set k : ℝ → ℝ := fun u => s * (pz u * Real.exp (s * Iz u)) with hk_def
  set m : ℝ → ℝ := fun u => Real.exp (-α * J u) with hm_def
  have hkc : Continuous k := continuous_const.mul (hpzc.mul (Real.continuous_exp.comp
    (continuous_const.mul hIzc)))
  have hmc : Continuous m := Real.continuous_exp.comp (continuous_const.mul hJc)
  have hk0 : ∀ u, 0 ≤ u → 0 ≤ k u := fun u _ =>
    mul_nonneg hs.le (mul_nonneg (hz.rpath_pos hz0 u).le (Real.exp_pos _).le)
  have hprod : ∀ u, 0 ≤ u → s * p u * Real.exp (s * I u) = k u * m u := by
    intro u hu
    simp only [hk_def, hm_def]
    rw [mul_assoc, hpe u hu, hpze u hu, mul_assoc, mul_assoc, ← Real.exp_add]
    ring_nf
  have hexpI : ∀ t, 0 ≤ t → Real.exp (s * I t) = 1 + ∫ u in (0 : ℝ)..t, k u * m u := by
    intro t ht
    have h := exp_integral_eq hpc s t
    have hc : ∫ u in (0 : ℝ)..t, s * p u * Real.exp (s * ∫ v in (0 : ℝ)..u, p v) =
        ∫ u in (0 : ℝ)..t, k u * m u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le ht] at hu
      exact hprod u hu.1
    rw [hc] at h
    exact h
  have hexpIz : ∀ t, 0 ≤ t → Real.exp (s * Iz t) = 1 + ∫ u in (0 : ℝ)..t, k u := by
    intro t ht
    have h := exp_integral_eq hpzc s t
    have hc : ∫ u in (0 : ℝ)..t, s * pz u * Real.exp (s * ∫ v in (0 : ℝ)..u, pz v) =
        ∫ u in (0 : ℝ)..t, k u := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [hk_def, hIz_def]
      ring
    rw [hc] at h
    exact h
  -- the ratio
  have hratio : ∀ t, 0 ≤ t → p t = pz t *
      (m t * (1 + ∫ u in (0 : ℝ)..t, k u) / (1 + ∫ u in (0 : ℝ)..t, k u * m u)) := by
    intro t ht
    rw [← hexpI t ht, ← hexpIz t ht]
    have h1 := hprod t ht
    have hE : Real.exp (s * I t) ≠ 0 := (Real.exp_pos _).ne'
    rw [mul_div_assoc', eq_div_iff hE]
    have h3 : s * (p t * Real.exp (s * I t)) = s * (pz t * (m t * Real.exp (s * Iz t))) := by
      rw [← mul_assoc, h1]
      simp only [hk_def]
      ring
    exact mul_left_cancel₀ hs.ne' h3
  -- predator decay and convergence of `J`
  have hd := predatorDeath_pos a Γ ha
  have hexp := hy.predator_exp_bound ha hx0 hx1 (he 0) (he 1) h1.le le_rfl h2
  obtain ⟨⟨Ji, hJlim, hJle⟩, hqlim⟩ := tendsto_integral_of_exp_bound hqc
    (fun u _ => (hy.rpath_pos hx1 u).le) hx1.le (by linarith) hexp
  have hmanti : ∀ u v, 0 ≤ u → u ≤ v → m v ≤ m u := by
    intro u v hu huv
    simp only [hm_def]
    apply Real.exp_le_exp.2
    have : J u ≤ J v := by
      have hs := intervalIntegral.integral_add_adjacent_intervals
        (hqc.intervalIntegrable (μ := volume) 0 u) (hqc.intervalIntegrable u v)
      have : 0 ≤ ∫ w in u..v, q w :=
        intervalIntegral.integral_nonneg huv fun w _ => (hy.rpath_pos hx1 w).le
      simp only [hJ_def]
      linarith
    nlinarith
  have hmlim : Tendsto m atTop (𝓝 (Real.exp (-α * Ji))) :=
    (Real.continuous_exp.tendsto _).comp (hJlim.const_mul (-α))
  -- `∫ k → ∞`
  have hKlim : Tendsto (fun t => ∫ u in (0 : ℝ)..t, k u) atTop atTop := by
    have hk_eq : ∀ u, 0 ≤ u → k u = s * (x 0 * Real.exp (c * u + e 0 u.toNNReal)) := by
      intro u hu; simp only [hk_def]; rw [hpze u hu]
    refine tendsto_atTop_mono' atTop ?_ ((tendsto_id.const_mul_atTop (show 0 < s * x 0 / 2 by
      positivity)))
    filter_upwards [he 0 (c / 2) (by linarith), eventually_ge_atTop 0] with t ht ht0
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hkc.intervalIntegrable (μ := volume) 0 (t / 2)) (hkc.intervalIntegrable (t / 2) t)
    have hA : 0 ≤ ∫ u in (0 : ℝ)..(t / 2), k u :=
      intervalIntegral.integral_nonneg (by linarith) fun u hu => hk0 u hu.1
    have hB : ∫ u in (t / 2)..t, s * x 0 ≤ ∫ u in (t / 2)..t, k u := by
      apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hkc.intervalIntegrable _ _)
      intro u hu
      have hu0 : 0 ≤ u := by linarith [hu.1]
      rw [hk_eq u hu0]
      have h3 := ht u hu0 hu.2
      have h4 : 0 ≤ c * u + e 0 u.toNNReal := by
        have := neg_abs_le (e 0 u.toNNReal)
        nlinarith [hu.1]
      have : 1 ≤ Real.exp (c * u + e 0 u.toNNReal) := Real.one_le_exp h4
      have : 0 < s * x 0 := by positivity
      nlinarith
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hB
    simp only [id]
    nlinarith
  have hrlim := tendsto_ratio_integral hkc hk0 hmc hmanti (Real.exp_pos _) hmlim hKlim
  -- conclusion
  intro R ε hε
  set R' := max R 0 + 1
  have hR' : 0 < R' := by positivity
  filter_upwards [(hrlim.sub_const 1).abs.eventually (ge_mem_nhds (show |1 - (1:ℝ)| < ε / R' by
      simp only [sub_self, abs_zero]; positivity)),
    hqlim.eventually (ge_mem_nhds hε), eventually_ge_atTop 0] with u hr hqu hu0 hzR
  have hpz_le : pz u ≤ R' := by
    have : |rpath z u 0| ≤ ‖rpath z u‖ := by
      have := norm_le_pi_norm (rpath z u) 0
      rwa [Real.norm_eq_abs] at this
    have h := abs_le.1 (this.trans hzR)
    simp only [hpz_def]
    linarith [le_max_left R 0]
  have hpz0 : 0 < pz u := hz.rpath_pos hz0 u
  rw [pi_norm_le_iff_of_nonneg hε.le]
  intro i
  fin_cases i
  · simp only [Pi.sub_apply, Real.norm_eq_abs]
    change |p u - pz u| ≤ ε
    rw [hratio u hu0]
    rw [show pz u * (m u * (1 + ∫ w in (0 : ℝ)..u, k w) / (1 + ∫ w in (0 : ℝ)..u, k w * m w)) -
      pz u = pz u * (m u * (1 + ∫ w in (0 : ℝ)..u, k w) / (1 + ∫ w in (0 : ℝ)..u, k w * m w) - 1)
      by ring]
    rw [abs_mul, abs_of_pos hpz0]
    have hr' : |m u * (1 + ∫ w in (0 : ℝ)..u, k w) / (1 + ∫ w in (0 : ℝ)..u, k w * m w) - 1|
        ≤ ε / R' := hr
    calc pz u * |m u * (1 + ∫ w in (0 : ℝ)..u, k w) / (1 + ∫ w in (0 : ℝ)..u, k w * m w) - 1|
        ≤ R' * (ε / R') := by gcongr
      _ = ε := by field_simp
  · simp only [Pi.sub_apply, Real.norm_eq_abs]
    change |rpath y u 1 - rpath z u 1| ≤ ε
    rw [hzq, sub_zero, abs_of_pos (hy.rpath_pos hx1 u)]
    exact hqu

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/-!
# Regime (ii): reduction to the face
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
open WantedExt.Biology.StochasticFoodChainWanted

variable {a : Coefficients 2} {Γ : Matrix (Fin 2) (Fin 2) ℝ}

lemma invasion_two_lt (ha : a.Positive) (h2 : invasion a Γ 2 < 0) :
    -predatorDeath a Γ 1 + a.efficiency 1 * (preyGrowth a Γ / a.selfLimitation) < 0 := by
  rwa [invasion_two a Γ ha.1.ne'] at h2

/- Occupation limits of interior paths from occupation limits of face paths. -/
theorem interior_of_face {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ha : a.Positive) {B : Fin 2 → ℝ≥0 → Ω → ℝ} (hB : ∀ k, IsBrownianReal (B k) P)
    {X : ℝ≥0 → State 2 → Ω → State 2} (hX : IsFoodChain P a Γ B X)
    (h1 : 0 < invasion a Γ 1) (h2 : invasion a Γ 2 < 0)
    (π : Measure (State 2)) [IsProbabilityMeasure π]
    (hconv : ∀ y ∈ face 2 1, ∀ᵐ ω ∂P, OccupationConverges X y ω π) :
    ∀ x ∈ openOrthant 2, ∀ᵐ ω ∂P, OccupationConverges X x ω π := by
  intro x hx
  have hxc : x ∈ closedOrthant 2 := fun k => (hx k).le
  have hzf : faceStart x ∈ face 2 1 := faceStart_mem_face (hx 0)
  filter_upwards [ae_goodPath hX hxc, ae_goodPath hX (face_mem_closedOrthant hzf),
    ae_growth (Γ := Γ) hB, hconv _ hzf] with ω hy hz hg hc
  have hc1 : preyGrowth a Γ > 0 := by rwa [invasion_one] at h1
  have hsync := sync_interior_face ha hc1 (invasion_two_lt ha h2) hx hy hz hg
  have hlim : ∀ f : State 2 →ᵇ ℝ, Tendsto (cesaro (fun u => f (rpath (fun t => X t (faceStart x) ω)
      u))) atTop (𝓝 (∫ z, f z ∂π)) := fun f => cesaro_of_occupation hz.cont f (hc f)
  intro f
  exact tendsto_occupation_of_cesaro hy.cont f
    (tendsto_cesaro_transfer (continuous_rpath hy.cont) (continuous_rpath hz.cont) π hlim hsync f)

/-! ### Uniqueness of the invariant law on the face -/

section Kernel

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → State 2 → Ω → State 2}

lemma measurable_X_t (hXm : Measurable (fun z : ℝ≥0 × State 2 × Ω => X z.1 z.2.1 z.2.2))
    (t : ℝ≥0) : Measurable (fun p : State 2 × Ω => X t p.1 p.2) :=
  hXm.comp (measurable_const.prodMk measurable_id)

/- The transition kernel `z ↦ law of X t z`. -/
noncomputable def transKernel (hXm : Measurable (fun z : ℝ≥0 × State 2 × Ω => X z.1 z.2.1 z.2.2))
    (t : ℝ≥0) : Kernel (State 2) (State 2) where
  toFun z := transitionLaw P X t z
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have hm := measurable_X_t hXm t
    have : (fun z => transitionLaw P X t z A) =
        fun z => P (Prod.mk z ⁻¹' {p : State 2 × Ω | X t p.1 p.2 ∈ A}) := by
      funext z
      have hXz : Measurable (X t z) := hm.comp (measurable_const.prodMk measurable_id)
      rw [transitionLaw, Measure.map_apply hXz hA]
      rfl
    rw [this]
    exact measurable_measure_prodMk_left (hm hA)

instance (hXm : Measurable (fun z : ℝ≥0 × State 2 × Ω => X z.1 z.2.1 z.2.2)) (t : ℝ≥0) :
    IsMarkovKernel (transKernel (P := P) hXm t) := by
  constructor
  intro z
  change IsProbabilityMeasure (Measure.map (X t z) P)
  have hXz : Measurable (X t z) :=
    (measurable_X_t hXm t).comp (measurable_const.prodMk measurable_id)
  infer_instance

/- Invariance in integral form. -/
lemma integral_eq_of_invariant
    (hXm : Measurable (fun z : ℝ≥0 × State 2 × Ω => X z.1 z.2.1 z.2.2))
    {ν : Measure (State 2)} [IsProbabilityMeasure ν]
    (hinv : ∀ t A, MeasurableSet A → (∫⁻ x, transitionLaw P X t x A ∂ν) = ν A)
    (t : ℝ≥0) (f : State 2 →ᵇ ℝ) :
    ∫ y, f y ∂ν = ∫ z, ∫ ω, f (X t z ω) ∂P ∂ν := by
  set κ := transKernel (P := P) hXm t
  have hbind : κ ∘ₘ ν = ν := by
    ext A hA
    rw [Measure.bind_apply hA κ.measurable.aemeasurable]
    exact hinv t A hA
  have hm := measurable_X_t hXm t
  calc ∫ y, f y ∂ν = ∫ y, f y ∂(κ ∘ₘ ν) := by rw [hbind]
    _ = ∫ z, ∫ y, f y ∂κ z ∂ν := by
        rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
        · simp
        · rw [← Measure.comp_eq_comp_const_apply]
          exact f.integrable _
    _ = ∫ z, ∫ ω, f (X t z ω) ∂P ∂ν := by
        congr 1
        funext z
        change ∫ y, f y ∂(Measure.map (X t z) P) = _
        have hXz : Measurable (X t z) := hm.comp (measurable_const.prodMk measurable_id)
        rw [integral_map hXz.aemeasurable f.continuous.aestronglyMeasurable]

end Kernel

/- **Uniqueness of the invariant law on the face** from occupation limits of face paths. -/
theorem unique_of_face {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin 2 → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → State 2 → Ω → State 2} (hX : IsFoodChain P a Γ B X)
    (π : Measure (State 2)) [IsProbabilityMeasure π]
    (hconv : ∀ y ∈ face 2 1, ∀ᵐ ω ∂P, OccupationConverges X y ω π) :
    ∀ ν, InvariantOnFace P X 1 ν → ν = π := by
  intro ν ⟨hνp, hνface, hinv⟩
  have hXm := hX.1
  set g : ℝ × State 2 × Ω → State 2 := fun p => X p.1.toNNReal p.2.1 p.2.2 with hg
  have hgm : Measurable g :=
    hXm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  -- the time-averaged expectation
  set F : ℕ → State 2 → Ω → ℝ := fun n z ω => cesaro (fun u => f (X u.toNNReal z ω)) n with hF
  have hFm : ∀ n : ℕ, Measurable (Function.uncurry (F n)) := by
    intro n
    have hint : Measurable (fun p : State 2 × Ω => ∫ u in (0 : ℝ)..(n : ℝ), f (g
        (u, p.1, p.2))) := by
      have h0 : StronglyMeasurable (Function.uncurry
          (fun (p : State 2 × Ω) (u : ℝ) => f (g (u, p.1, p.2)))) := by
        apply Measurable.stronglyMeasurable
        exact f.continuous.measurable.comp (hgm.comp (measurable_snd.prodMk
          (measurable_fst.fst.prodMk measurable_fst.snd)))
      have h1 := h0.integral_prod_right (ν := volume.restrict (Set.Ioc (0 : ℝ) n))
      simp_rw [intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
      exact h1.measurable
    exact measurable_const.mul hint
  have hFb : ∀ n z ω, ‖F n z ω‖ ≤ ‖f‖ := by
    intro n z ω
    rcases (Nat.cast_nonneg (α := ℝ) n).lt_or_eq with hn | hn
    · simp only [hF, cesaro, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hn]
      rw [inv_mul_le_iff₀ hn]
      calc |∫ u in (0 : ℝ)..(n : ℝ), f (X u.toNNReal z ω)|
          ≤ ‖f‖ * |(n : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const
            fun u _ => f.norm_coe_le_norm _
        _ = (n : ℝ) * ‖f‖ := by rw [sub_zero, abs_of_pos hn, mul_comm]
    · simp [hF, cesaro, ← hn]
  -- invariance gives `∫ (∫ F n dP) dν = ∫ f dν`
  have hkey : ∀ n : ℕ, 0 < n → ∫ z, ∫ ω, F n z ω ∂P ∂ν = ∫ y, f y ∂ν := by
    intro n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hcomp : Measurable (fun p : ℝ × State 2 × Ω => f (g p)) := f.continuous.measurable.comp hgm
    set μT := volume.restrict (Set.Ioc (0 : ℝ) n) with hμT
    have : IsFiniteMeasure μT := by
      rw [hμT]; exact isFiniteMeasure_restrict.2 (by simp)
    have hbdd : ∀ p, ‖f (g p)‖ ≤ ‖f‖ := fun p => f.norm_coe_le_norm _
    -- swap the time integral to the outside
    have hinner : ∀ z, ∫ ω, F n z ω ∂P = (n : ℝ)⁻¹ * ∫ u, ∫ ω, f (g (u, z, ω)) ∂P ∂μT := by
      intro z
      simp only [hF, cesaro]
      rw [integral_const_mul]
      congr 1
      simp_rw [intervalIntegral.integral_of_le hn'.le]
      rw [integral_integral_swap]
      have : Measurable (Function.uncurry fun (ω : Ω) (u : ℝ) => f (g (u, z, ω))) :=
        hcomp.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
      exact (integrable_const ‖f‖).mono' this.aestronglyMeasurable
        (Eventually.of_forall fun p => hbdd (p.2, z, p.1))
    simp_rw [hinner]
    rw [integral_const_mul]
    have hswap : ∫ z, ∫ u, ∫ ω, f (g (u, z, ω)) ∂P ∂μT ∂ν =
        ∫ u, ∫ z, ∫ ω, f (g (u, z, ω)) ∂P ∂ν ∂μT := by
      rw [integral_integral_swap]
      have hm2 : Measurable (fun p : State 2 × ℝ => ∫ ω, f (g (p.2, p.1, ω)) ∂P) := by
        have h0 : StronglyMeasurable (Function.uncurry
            (fun (p : State 2 × ℝ) (ω : Ω) => f (g (p.2, p.1, ω)))) := by
          apply Measurable.stronglyMeasurable
          exact hcomp.comp (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))
        exact (h0.integral_prod_right (ν := P)).measurable
      refine (integrable_const ‖f‖).mono' hm2.aestronglyMeasurable
        (Eventually.of_forall fun p => ?_)
      calc ‖∫ ω, f (g (p.2, p.1, ω)) ∂P‖ ≤ ∫ ω, ‖f (g (p.2, p.1, ω))‖ ∂P :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ ω, ‖f‖ ∂P := integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun _ => hbdd _)
        _ = ‖f‖ := by simp
    rw [hswap]
    have hconst : ∀ u ∈ Set.Ioc (0 : ℝ) n, ∫ z, ∫ ω, f (g (u, z, ω)) ∂P ∂ν = ∫ y, f y ∂ν := by
      intro u hu
      rw [integral_eq_of_invariant hXm hinv u.toNNReal f]
    rw [setIntegral_congr_fun measurableSet_Ioc hconst]
    simp only [integral_const, MeasureTheory.measureReal_restrict_apply_univ, Real.volume_real_Ioc,
      sub_zero, smul_eq_mul]
    rw [max_eq_left hn'.le]
    field_simp
  -- dominated convergence twice
  have hlimz : ∀ᵐ z ∂ν, Tendsto (fun n : ℕ => ∫ ω, F n z ω ∂P) atTop (𝓝 (∫ y, f y ∂π)) := by
    have hface : ∀ᵐ z ∂ν, z ∈ face 2 1 := by
      rw [ae_iff]
      have : {a | ¬a ∈ face 2 1} = (face 2 1)ᶜ := rfl
      rw [this, measure_compl _ (measure_ne_top _ _), hνface, measure_univ, tsub_self]
      -- measurability of the face
      have : face 2 1 = {y : State 2 | 0 < y 0} ∩ {y | y 1 = 0} := by
        ext y
        constructor
        · intro hy; exact ⟨face_zero_pos hy, face_one_eq hy⟩
        · rintro ⟨h0, h1⟩ k
          fin_cases k
          · exact ⟨fun _ => h0, fun h => absurd h (by norm_num)⟩
          · exact ⟨fun h => absurd h (by norm_num), fun _ => h1⟩
      rw [this]
      exact (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
        (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const)
    filter_upwards [hface] with z hz
    have hzc : z ∈ closedOrthant 2 := face_mem_closedOrthant hz
    have hD := tendsto_integral_of_dominated_convergence (μ := P) (F := fun n ω => F n z ω)
      (f := fun _ : Ω => ∫ y, f y ∂π) (fun _ => ‖f‖)
      (fun n => ((hFm n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun ω => hFb n z ω) (by
        filter_upwards [ae_goodPath hX hzc, hconv z hz] with ω hy hc
        have := cesaro_of_occupation hy.cont f (hc f)
        exact this.comp tendsto_natCast_atTop_atTop)
    simpa using hD
  have hlim : Tendsto (fun n : ℕ => ∫ z, ∫ ω, F n z ω ∂P ∂ν) atTop
      (𝓝 (∫ z, ∫ y, f y ∂π ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => ?_)
      (integrable_const _) (fun n => Eventually.of_forall fun z => ?_) hlimz
    · exact (StronglyMeasurable.integral_prod_right
        (hFm n).stronglyMeasurable).aestronglyMeasurable
    · calc ‖∫ ω, F n z ω ∂P‖ ≤ ∫ ω, ‖F n z ω‖ ∂P := norm_integral_le_integral_norm _
        _ ≤ ∫ ω, ‖f‖ ∂P := integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun ω => hFb n z ω)
        _ = ‖f‖ := by simp
  have hev : ∀ᶠ n : ℕ in atTop, ∫ z, ∫ ω, F n z ω ∂P ∂ν = ∫ y, f y ∂ν := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact hkey n hn
  have := tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
  rw [integral_const, show ν.real univ = 1 by simp, one_smul] at this
  exact this.symm

/- **Regime (ii), reduced to the face.** If the face paths have a.s. occupation limit `π` and
`π` is invariant on the face, then `π` is the unique invariant law on the face and the interior
paths have the same a.s. occupation limit. -/
theorem regime_ii_of_face {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a : Coefficients 2) (ha : a.Positive) (Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ k, IsBrownianReal (B k) P)
    (X : ℝ≥0 → State 2 → Ω → State 2) (hX : IsFoodChain P a Γ B X)
    (h1 : 0 < invasion a Γ 1) (h2 : invasion a Γ 2 < 0)
    (π : Measure (State 2)) (hπ : InvariantOnFace P X 1 π)
    (hconv : ∀ y ∈ face 2 1, ∀ᵐ ω ∂P, OccupationConverges X y ω π) :
    ∃ π : Measure (State 2), InvariantOnFace P X 1 π ∧
      (∀ ν, InvariantOnFace P X 1 ν → ν = π) ∧
      ∀ x ∈ openOrthant 2, ∀ᵐ ω ∂P, OccupationConverges X x ω π := by
  have := hπ.1
  exact ⟨π, hπ, unique_of_face hX π hconv, interior_of_face ha hB hX h1 h2 π hconv⟩

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/-!
# The prey noise: Gaussian structure and a measurable continuous version
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
open WantedExt.Biology.StochasticFoodChainWanted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/- The prey noise `E₀(t) = ∑ l, Γ l 0 * B l t`. -/
def preyNoise (Γ : Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 2 → ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => ∑ l : Fin 2, Γ l 0 * B l t ω

/- The prey noise variance `σ₀₀ = ∑ l, Γ l 0 ^ 2`. -/
def sig0 (Γ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := ∑ l : Fin 2, Γ l 0 ^ 2

lemma sig0_nonneg (Γ : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ sig0 Γ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

variable {Γ : Matrix (Fin 2) (Fin 2) ℝ} {B : Fin 2 → ℝ≥0 → Ω → ℝ}

lemma preyNoise_isGaussianProcess (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P) :
    IsGaussianProcess (preyNoise Γ B) P := by
  constructor
  intro I
  -- the restrictions of the two Brownian motions are independent Gaussian vectors
  have hind : iIndepFun (fun k ω => I.restrict (fun t => B k t ω)) P := by
    have := hBindep.comp (fun _ (w : ℝ≥0 → ℝ) => I.restrict w) (fun _ => I.measurable_restrict)
    exact this
  have hG : ∀ k, HasGaussianLaw (fun ω => I.restrict (fun t => B k t ω)) P := fun k =>
    ((hB k).toIsPreBrownianReal.isGaussianProcess).hasGaussianLaw I
  have hjoint := iIndepFun.hasGaussianLaw hG hind
  let L : (Fin 2 → (I → ℝ)) →L[ℝ] (I → ℝ) :=
    { toFun v := fun i => ∑ l : Fin 2, Γ l 0 * v l i
      map_add' v w := by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' c v := by ext i; simp; ring_nf
      cont := by fun_prop }
  have := hjoint.map L
  convert this using 1
  funext ω
  rfl

lemma preyNoise_memLp (hB : ∀ k, IsBrownianReal (B k) P) (t : ℝ≥0) :
    MemLp (preyNoise Γ B t) 2 P := by
  have : preyNoise Γ B t = ∑ l : Fin 2, fun ω => Γ l 0 * B l t ω := by
    funext ω; simp [preyNoise]
  rw [this]
  exact memLp_finsetSum' _ fun l _ =>
    (((hB l).toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval t).memLp_two).const_mul _

lemma preyNoise_integral (hB : ∀ k, IsBrownianReal (B k) P) (t : ℝ≥0) :
    ∫ ω, preyNoise Γ B t ω ∂P = 0 := by
  simp only [preyNoise]
  rw [integral_finsetSum _ fun l _ => ((hB l).toIsPreBrownianReal.integrable_eval t).const_mul _]
  simp [integral_const_mul, (hB _).toIsPreBrownianReal.integral_eval]

lemma preyNoise_covariance [IsProbabilityMeasure P] (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P) (s t : ℝ≥0) :
    cov[preyNoise Γ B s, preyNoise Γ B t; P] = sig0 Γ * min (s : ℝ) t := by
  have hmem : ∀ l (u : ℝ≥0), MemLp (fun ω => Γ l 0 * B l u ω) 2 P := fun l u =>
    (((hB l).toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval u).memLp_two).const_mul _
  have h1 : preyNoise Γ B s = ∑ l : Fin 2, fun ω => Γ l 0 * B l s ω := by
    funext ω; simp [preyNoise]
  have h2 : preyNoise Γ B t = ∑ l : Fin 2, fun ω => Γ l 0 * B l t ω := by
    funext ω; simp [preyNoise]
  rw [h1, h2, covariance_sum_sum (fun l => hmem l s) (fun l => hmem l t)]
  have hcross : ∀ l l' : Fin 2, cov[fun ω => Γ l 0 * B l s ω, fun ω => Γ l' 0 * B l' t ω; P] =
      if l = l' then Γ l 0 ^ 2 * min (s : ℝ) t else 0 := by
    intro l l'
    rw [covariance_const_mul_left, covariance_const_mul_right]
    split_ifs with h
    · subst h
      rw [(hB l).toIsPreBrownianReal.covariance_fun_eval]
      push_cast
      ring
    · have hi : IndepFun (B l s) (B l' t) P := by
        have := (hBindep.indepFun h).comp (measurable_pi_apply s) (measurable_pi_apply t)
        exact this
      rw [hi.covariance_eq_zero
        ((hB l).toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
        ((hB l').toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval t).memLp_two]
      ring
  simp only [hcross, sig0, Fin.sum_univ_two]
  simp
  ring

/-! ### A measurable continuous version of the prey noise -/

/- The prey start used to read off the noise. -/
def yStar : State 2 := ![1, 0]

lemma yStar_mem_face : yStar ∈ face 2 1 := by
  have : yStar = faceStart (![1, 1]) := rfl
  rw [this]
  exact faceStart_mem_face (by simp)

variable {a : Coefficients 2} {X : ℝ≥0 → State 2 → Ω → State 2}

/- The noise read off the face path from `yStar`. -/
noncomputable def noiseForm (a : Coefficients 2) (Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (X : ℝ≥0 → State 2 → Ω → State 2) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.log (X t yStar ω 0) - preyGrowth a Γ * t +
    a.selfLimitation * ∫ u in (0 : ℝ)..t, X u.toNNReal yStar ω 0

lemma measurable_noiseForm (hXm : Measurable (fun z : ℝ≥0 × State 2 × Ω => X z.1 z.2.1 z.2.2))
    (t : ℝ≥0) : Measurable (noiseForm a Γ X t) := by
  have hX0 : Measurable (fun p : ℝ × Ω => X p.1.toNNReal yStar p.2 0) :=
    (measurable_pi_apply 0).comp (hXm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk
      (measurable_const.prodMk measurable_snd)))
  have hint : Measurable (fun ω => ∫ u in (0 : ℝ)..t, X u.toNNReal yStar ω 0) := by
    have h0 : StronglyMeasurable (Function.uncurry
        (fun (ω : Ω) (u : ℝ) => X u.toNNReal yStar ω 0)) :=
      (hX0.comp (measurable_snd.prodMk measurable_fst)).stronglyMeasurable
    have h1 := h0.integral_prod_right (ν := volume.restrict (Set.Ioc (0 : ℝ) t))
    simp_rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    exact h1.measurable
  have hXt : Measurable (fun ω => X t yStar ω 0) :=
    (measurable_pi_apply 0).comp (hXm.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id)))
  exact ((Real.measurable_log.comp hXt).sub measurable_const).add (measurable_const.mul hint)

omit [MeasurableSpace Ω] in
lemma noiseForm_eq {ω : Ω} {e : Fin 2 → ℝ≥0 → ℝ}
    (hy : GoodPath a Γ yStar e (fun t => X t yStar ω)) (t : ℝ≥0) :
    noiseForm a Γ X t ω = e 0 t := by
  have hlog := hy.log_eq t 0 (by simp [yStar])
  have hz : ∀ u, rpath (fun t => X t yStar ω) u 1 = 0 := fun u => hy.zero _ 1 (by simp [yStar])
  have hJ : ∫ u in (0 : ℝ)..(t : ℝ), rpath (fun t => X t yStar ω) u 1 = 0 := by simp [hz]
  rw [hy.integral_logDrift_zero, hJ] at hlog
  have h1 : yStar 0 = 1 := rfl
  rw [h1, Real.log_one] at hlog
  unfold noiseForm
  rw [hlog]
  simp only [rpath]
  ring

omit [MeasurableSpace Ω] in
lemma continuous_noiseForm {ω : Ω} {e : Fin 2 → ℝ≥0 → ℝ}
    (hy : GoodPath a Γ yStar e (fun t => X t yStar ω)) :
    Continuous (fun t => noiseForm a Γ X t ω) := by
  have hp : Continuous (fun u : ℝ => X u.toNNReal yStar ω 0) :=
    continuous_rpath_apply hy.cont 0
  have hpos : ∀ t, X t yStar ω 0 ≠ 0 := fun t => (hy.pos t 0 (by simp [yStar])).ne'
  have h1 : Continuous (fun t : ℝ≥0 => X t yStar ω 0) := (continuous_apply 0).comp hy.cont
  have h2 : Continuous (fun t : ℝ≥0 => ∫ u in (0 : ℝ)..(t : ℝ), X u.toNNReal yStar ω 0) :=
    (continuous_primitive' hp).comp NNReal.continuous_coe
  unfold noiseForm
  exact ((h1.log hpos).sub (continuous_const.mul NNReal.continuous_coe)).add
    (continuous_const.mul h2)

/- The good set on which the `yStar` path is good, as a measurable set of full measure. -/
noncomputable def goodSet (P : Measure Ω) (a : Coefficients 2) (Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → State 2 → Ω → State 2) : Set Ω :=
  (toMeasurable P {ω | ¬ GoodPath a Γ yStar (noiseOf Γ B ω) (fun t => X t yStar ω)})ᶜ

lemma measurableSet_goodSet : MeasurableSet (goodSet P a Γ B X) :=
  (measurableSet_toMeasurable _ _).compl

lemma goodPath_of_mem_goodSet {ω : Ω} (h : ω ∈ goodSet P a Γ B X) :
    GoodPath a Γ yStar (noiseOf Γ B ω) (fun t => X t yStar ω) := by
  by_contra hc
  exact h (subset_toMeasurable _ _ hc)

lemma ae_mem_goodSet
    (hX : IsFoodChain P a Γ B X) : ∀ᵐ ω ∂P, ω ∈ goodSet P a Γ B X := by
  have h := ae_goodPath hX (face_mem_closedOrthant yStar_mem_face)
  rw [ae_iff] at h ⊢
  have : {ω | ¬ ω ∈ goodSet P a Γ B X} =
      toMeasurable P {ω | ¬ GoodPath a Γ yStar (noiseOf Γ B ω) (fun t => X t yStar ω)} := by
    ext ω; simp [goodSet]
  rw [this, measure_toMeasurable]
  exact h

open Classical in
/- **The continuous noise path**, a measurable map into `C(ℝ≥0, ℝ)`. -/
noncomputable def noisePath (P : Measure Ω) (a : Coefficients 2) (Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → State 2 → Ω → State 2) (ω : Ω) : C(ℝ≥0, ℝ) :=
  if h : ω ∈ goodSet P a Γ B X then
    ⟨fun t => noiseForm a Γ X t ω, continuous_noiseForm (goodPath_of_mem_goodSet h)⟩
  else 0

lemma noisePath_apply (ω : Ω) (t : ℝ≥0) :
    noisePath P a Γ B X ω t = (goodSet P a Γ B X).indicator (noiseForm a Γ X t) ω := by
  classical
  unfold noisePath
  split_ifs with h
  · simp [h]
  · simp [h]

lemma measurable_noisePath (hX : IsFoodChain P a Γ B X) : Measurable
    (noisePath P a Γ B X) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  simp_rw [noisePath_apply]
  exact (measurable_noiseForm hX.1 t).indicator measurableSet_goodSet

lemma ae_noisePath_eq (hX : IsFoodChain P a Γ B X) :
    ∀ᵐ ω ∂P, ∀ t, noisePath P a Γ B X ω t = preyNoise Γ B t ω := by
  filter_upwards [ae_mem_goodSet hX] with ω hω t
  rw [noisePath_apply, Set.indicator_of_mem hω, noiseForm_eq (goodPath_of_mem_goodSet hω)]
  rfl

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/-!
# Path tools: laws of Gaussian processes and of continuous paths
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/- **Finite-dimensional laws of centered Gaussian processes are determined by covariances.** -/
lemma fdd_eq_of_cov {T : Type*} {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {U : T → Ω₁ → ℝ} {V : T → Ω₂ → ℝ} (hU : IsGaussianProcess U P₁) (hV : IsGaussianProcess V P₂)
    (hU0 : ∀ t, ∫ ω, U t ω ∂P₁ = 0) (hV0 : ∀ t, ∫ ω, V t ω ∂P₂ = 0)
    (hcov : ∀ s t, cov[U s, U t; P₁] = cov[V s, V t; P₂]) (I : Finset T) :
    P₁.map (fun ω => I.restrict (fun t => U t ω)) = P₂.map (fun ω => I.restrict
        (fun t => V t ω)) := by
  have mU : AEMeasurable (fun ω => I.restrict (fun t => U t ω)) P₁ :=
    (hU.hasGaussianLaw I).aemeasurable
  have mV : AEMeasurable (fun ω => I.restrict (fun t => V t ω)) P₂ :=
    (hV.hasGaussianLaw I).aemeasurable
  apply (MeasurableEquiv.toLp 2 (I → ℝ)).map_measurableEquiv_injective
  rw [AEMeasurable.map_map_of_aemeasurable (MeasurableEquiv.measurable _).aemeasurable mU,
    AEMeasurable.map_map_of_aemeasurable (MeasurableEquiv.measurable _).aemeasurable mV,
    MeasurableEquiv.coe_toLp]
  have gU : HasGaussianLaw ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm ∘
      (fun ω => I.restrict (fun t => U t ω))) P₁ :=
    (hU.hasGaussianLaw I).map_equiv _
  have gV : HasGaussianLaw ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm ∘
      (fun ω => I.restrict (fun t => V t ω))) P₂ :=
    (hV.hasGaussianLaw I).map_equiv _
  rw [PiLp.coe_symm_continuousLinearEquiv] at gU gV
  have := gU.isGaussian_map
  have := gV.isGaussian_map
  have hUi : ∀ t, Integrable (U t) P₁ := fun t => (hU.hasGaussianLaw_eval t).integrable
  have hVi : ∀ t, Integrable (V t) P₂ := fun t => (hV.hasGaussianLaw_eval t).integrable
  apply IsGaussian.ext
  · rw [integral_map gU.aemeasurable aestronglyMeasurable_id,
      integral_map gV.aemeasurable aestronglyMeasurable_id]
    simp only [id, Function.comp_apply]
    rw [← PiLp.coe_symm_continuousLinearEquiv 2 ℝ, ContinuousLinearEquiv.integral_comp_comm,
      ContinuousLinearEquiv.integral_comp_comm]
    congr 1
    ext i
    rw [eval_integral (f := fun ω => I.restrict (fun t => U t ω)) (fun j => hUi j),
      eval_integral (f := fun ω => I.restrict (fun t => V t ω)) (fun j => hVi j)]
    simp [hU0, hV0]
  · ext x y
    have e1 := covarianceBilin_apply_pi (μ := P₁) (X := fun (i : I) ω => U i ω)
      (fun i => (hU.hasGaussianLaw_eval i).memLp_two) x y
    have e2 := covarianceBilin_apply_pi (μ := P₂) (X := fun (i : I) ω => V i ω)
      (fun i => (hV.hasGaussianLaw_eval i).memLp_two) x y
    change covarianceBilin (Measure.map (fun ω => WithLp.toLp 2 fun (i : I) => U i ω) P₁) x y =
      covarianceBilin (Measure.map (fun ω => WithLp.toLp 2 fun (i : I) => V i ω) P₂) x y
    rw [e1, e2]
    simp [hcov]

/- The coercion `C(X, ℝ) → (X → ℝ)`. -/
lemma comap_coe_pi {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace X] :
    MeasurableSpace.comap (fun f : C(X, ℝ) => (f : X → ℝ)) MeasurableSpace.pi =
      ContinuousMap.measurableSpace := by
  change _ = borel C(X, ℝ)
  rw [ContinuousMap.borel_eq_iSup_comap_eval, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  congr 1
  funext x
  rw [MeasurableSpace.comap_comp]
  rfl

lemma measurable_coe_pi {X : Type*} [TopologicalSpace X] :
    Measurable (fun f : C(X, ℝ) => (f : X → ℝ)) :=
  measurable_pi_iff.2 fun x => ContinuousMap.measurable_eval x

lemma exists_preimage_coe {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace X] {S : Set C(X, ℝ)} (hS : MeasurableSet S) :
    ∃ T : Set (X → ℝ), MeasurableSet T ∧ (fun f : C(X, ℝ) => (f : X → ℝ)) ⁻¹' T = S := by
  have : MeasurableSet[MeasurableSpace.comap (fun f : C(X, ℝ) => (f : X → ℝ))
      MeasurableSpace.pi] S := by
    rw [comap_coe_pi]; exact hS
  exact MeasurableSpace.measurableSet_comap.1 this

/- **Laws of continuous paths are determined by finite-dimensional laws.** -/
lemma map_eq_of_fdd {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace X] {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {g₁ : Ω₁ → C(X, ℝ)} {g₂ : Ω₂ → C(X, ℝ)} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (h : ∀ I : Finset X, P₁.map (fun ω => I.restrict (fun t => g₁ ω t)) =
      P₂.map (fun ω => I.restrict (fun t => g₂ ω t))) :
    P₁.map g₁ = P₂.map g₂ := by
  set ι := fun f : C(X, ℝ) => (f : X → ℝ)
  have hι : Measurable ι := measurable_coe_pi
  have hproj : P₁.map (ι ∘ g₁) = P₂.map (ι ∘ g₂) := by
    apply IsProjectiveLimit.unique (P := fun J => P₂.map (fun ω => J.restrict (fun t => g₂ ω t)))
    · intro J
      rw [Measure.map_map (Finset.measurable_restrict _) (hι.comp hg₁)]
      change _ = P₂.map (fun ω => J.restrict (fun t => g₂ ω t))
      rw [← h J]
      rfl
    · intro J
      rw [Measure.map_map (Finset.measurable_restrict _) (hι.comp hg₂)]
      rfl
  ext S hS
  obtain ⟨T, hT, rfl⟩ := exists_preimage_coe hS
  rw [Measure.map_apply hg₁ (hι hT), Measure.map_apply hg₂ (hι hT)]
  have e1 := Measure.map_apply (μ := P₁) (hι.comp hg₁) hT
  have e2 := Measure.map_apply (μ := P₂) (hι.comp hg₂) hT
  rw [hproj] at e1
  rw [← Set.preimage_comp, ← Set.preimage_comp, ← e1, e2]

/- **Independence of continuous paths from independence of the coordinate processes.** -/
lemma indepFun_of_coe {X Y : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [TopologicalSpace Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g₁ : Ω → C(X, ℝ)} {g₂ : Ω → C(Y, ℝ)}
    (h : IndepFun (fun ω => (g₁ ω : X → ℝ)) (fun ω => (g₂ ω : Y → ℝ)) P) :
    IndepFun g₁ g₂ P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S₁ S₂ hS₁ hS₂
  obtain ⟨T₁, hT₁, rfl⟩ := exists_preimage_coe hS₁
  obtain ⟨T₂, hT₂, rfl⟩ := exists_preimage_coe hS₂
  exact h T₁ T₂ hT₁ hT₂

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/-!
# The real-time noise path: covariances, shift and reversal laws, independence
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
open WantedExt.Biology.StochasticFoodChainWanted

/- Clamp to `[0, ℓ]`. -/
noncomputable def clampTo (ℓ r : ℝ) : ℝ := max 0 (min r ℓ)

lemma clampTo_nonneg (ℓ r : ℝ) : 0 ≤ clampTo ℓ r := le_max_left _ _
lemma clampTo_le {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (r : ℝ) : clampTo ℓ r ≤ ℓ :=
  max_le hℓ (min_le_right _ _)
lemma clampTo_of_mem {ℓ r : ℝ} (h0 : 0 ≤ r) (hr : r ≤ ℓ) : clampTo ℓ r = r := by
  simp [clampTo, min_eq_left hr, max_eq_right h0]
lemma continuous_clampTo (ℓ : ℝ) : Continuous (clampTo ℓ) := by
  unfold clampTo; fun_prop

/- The reversed window `r ↦ w t - w (t - clamp r)` of length `ℓ` ending at `t`. -/
noncomputable def revPiece (w : C(ℝ, ℝ)) (t ℓ : ℝ) : C(ℝ, ℝ) :=
  ⟨fun r => w t - w (t - clampTo ℓ r), by
    have := continuous_clampTo ℓ
    fun_prop⟩

/- The path stopped at `ℓ` (and frozen before `0`). -/
noncomputable def stopPiece (w : C(ℝ, ℝ)) (ℓ : ℝ) : C(ℝ, ℝ) :=
  ⟨fun r => w (clampTo ℓ r), by
    have := continuous_clampTo ℓ
    fun_prop⟩

/- The increments after time `u`. -/
noncomputable def shiftPiece (w : C(ℝ, ℝ)) (u : ℝ) : C(ℝ, ℝ) :=
  ⟨fun r => w (u + max r 0) - w u, by fun_prop⟩

@[simp] lemma revPiece_apply (w : C(ℝ, ℝ)) (t ℓ r : ℝ) :
    revPiece w t ℓ r = w t - w (t - clampTo ℓ r) := rfl
@[simp] lemma stopPiece_apply (w : C(ℝ, ℝ)) (ℓ r : ℝ) : stopPiece w ℓ r = w (clampTo ℓ r) := rfl
@[simp] lemma shiftPiece_apply (w : C(ℝ, ℝ)) (u r : ℝ) :
    shiftPiece w u r = w (u + max r 0) - w u := rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma measurable_revPiece {W : Ω → C(ℝ, ℝ)} (hW : Measurable W) (t ℓ : ℝ) :
    Measurable (fun ω => revPiece (W ω) t ℓ) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro r
  exact ((ContinuousMap.measurable_eval t).comp hW).sub
    ((ContinuousMap.measurable_eval _).comp hW)

lemma measurable_stopPiece {W : Ω → C(ℝ, ℝ)} (hW : Measurable W) (ℓ : ℝ) :
    Measurable (fun ω => stopPiece (W ω) ℓ) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro r
  change Measurable (fun ω => W ω (clampTo ℓ r))
  exact (ContinuousMap.measurable_eval _).comp hW

lemma measurable_shiftPiece {W : Ω → C(ℝ, ℝ)} (hW : Measurable W) (u : ℝ) :
    Measurable (fun ω => shiftPiece (W ω) u) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro r
  exact ((ContinuousMap.measurable_eval _).comp hW).sub ((ContinuousMap.measurable_eval u).comp hW)

/- Hypotheses on a centered Gaussian path with covariance `σ min s⁺ t⁺`. -/
structure IsNoisePath (P : Measure Ω) (W : Ω → C(ℝ, ℝ)) (σ : ℝ) : Prop where
  meas : Measurable W
  gauss : IsGaussianProcess (fun t ω => W ω t) P
  mean : ∀ t, ∫ ω, W ω t ∂P = 0
  cov : ∀ s t, cov[fun ω => W ω s, fun ω => W ω t; P] = σ * min (max s 0) (max t 0)
  nonneg : 0 ≤ σ

namespace IsNoisePath

variable {W : Ω → C(ℝ, ℝ)} {σ : ℝ}

omit [IsProbabilityMeasure P] in
lemma memLp (hW : IsNoisePath P W σ) (t : ℝ) : MemLp (fun ω => W ω t) 2 P :=
  (hW.gauss.hasGaussianLaw_eval t).memLp_two

omit [IsProbabilityMeasure P] in
lemma integrable (hW : IsNoisePath P W σ) (t : ℝ) : Integrable (fun ω => W ω t) P :=
  (hW.gauss.hasGaussianLaw_eval t).integrable

omit [IsProbabilityMeasure P] in
lemma cov_nonneg (hW : IsNoisePath P W σ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cov[fun ω => W ω s, fun ω => W ω t; P] = σ * min s t := by
  rw [hW.cov, max_eq_left hs, max_eq_left ht]

/- Covariance of two increments. -/
lemma cov_incr (hW : IsNoisePath P W σ) (a b c d : ℝ) :
    cov[fun ω => W ω a - W ω b, fun ω => W ω c - W ω d; P] =
      cov[fun ω => W ω a, fun ω => W ω c; P] - cov[fun ω => W ω a, fun ω => W ω d; P] -
        cov[fun ω => W ω b, fun ω => W ω c; P] + cov[fun ω => W ω b, fun ω => W ω d; P] := by
  have e1 : (fun ω => W ω a - W ω b) = (fun ω => W ω a) - (fun ω => W ω b) := rfl
  have e2 : (fun ω => W ω c - W ω d) = (fun ω => W ω c) - (fun ω => W ω d) := rfl
  rw [e1, e2, covariance_sub_left (hW.memLp a) (hW.memLp b) ((hW.memLp c).sub (hW.memLp d)),
    covariance_sub_right (hW.memLp a) (hW.memLp c) (hW.memLp d),
    covariance_sub_right (hW.memLp b) (hW.memLp c) (hW.memLp d)]
  ring

omit [IsProbabilityMeasure P] in
lemma aemeasurable_eval (hW : IsNoisePath P W σ) (t : ℝ) : AEMeasurable (fun ω => W ω t) P :=
  ((ContinuousMap.measurable_eval t).comp hW.meas).aemeasurable

/- The reversed window is again a noise path on `[0, ℓ]`. -/
lemma map_revPiece (hW : IsNoisePath P W σ) {t ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hℓt : ℓ ≤ t) :
    P.map (fun ω => revPiece (W ω) t ℓ) = P.map (fun ω => stopPiece (W ω) ℓ) := by
  apply map_eq_of_fdd (measurable_revPiece hW.meas t ℓ) (measurable_stopPiece hW.meas ℓ)
  intro I
  have hU : IsGaussianProcess (fun r ω => revPiece (W ω) t ℓ r) P := by
    refine hW.gauss.of_isGaussianProcess fun r => ⟨{t, t - clampTo ℓ r},
      { toFun x := x ⟨t, by simp⟩ - x ⟨t - clampTo ℓ r, by simp⟩
        map_add' x y := by simp; abel
        map_smul' c x := by simp; ring }, fun ω => rfl⟩
  have hV : IsGaussianProcess (fun r ω => stopPiece (W ω) ℓ r) P := by
    refine hW.gauss.of_isGaussianProcess fun r => ⟨{clampTo ℓ r},
      { toFun x := x ⟨clampTo ℓ r, by simp⟩
        map_add' x y := by simp
        map_smul' c x := by simp }, fun ω => rfl⟩
  refine fdd_eq_of_cov hU hV (fun r => ?_) (fun r => ?_) (fun r r' => ?_) I
  · simp only [revPiece_apply]
    rw [integral_sub (hW.integrable _) (hW.integrable _), hW.mean, hW.mean, sub_zero]
  · exact hW.mean _
  · simp only [revPiece_apply, stopPiece_apply]
    rw [hW.cov_incr]
    have hc := clampTo_nonneg ℓ r
    have hc' := clampTo_nonneg ℓ r'
    have hcl := clampTo_le hℓ r
    have hcl' := clampTo_le hℓ r'
    have ht : 0 ≤ t := le_trans hℓ hℓt
    rw [hW.cov_nonneg ht ht, hW.cov_nonneg ht (by linarith), hW.cov_nonneg (by linarith) ht,
      hW.cov_nonneg (by linarith) (by linarith), hW.cov_nonneg hc hc']
    have e2 : min t (t - clampTo ℓ r') = t - clampTo ℓ r' := min_eq_right (by linarith)
    have e3 : min (t - clampTo ℓ r) t = t - clampTo ℓ r := min_eq_left (by linarith)
    rw [min_self, e2, e3, min_sub_sub_left]
    linear_combination (-σ) * min_add_max (clampTo ℓ r) (clampTo ℓ r')

/- The increments after `u` form a noise path. -/
lemma map_shiftPiece (hW : IsNoisePath P W σ) {u : ℝ} (hu : 0 ≤ u) :
    P.map (fun ω => shiftPiece (W ω) u) = P.map (fun ω => shiftPiece (W ω) 0) := by
  apply map_eq_of_fdd (measurable_shiftPiece hW.meas u) (measurable_shiftPiece hW.meas 0)
  intro I
  have hU : ∀ v, IsGaussianProcess (fun r ω => shiftPiece (W ω) v r) P := fun v => by
    refine hW.gauss.of_isGaussianProcess fun r => ⟨{v + max r 0, v},
      { toFun x := x ⟨v + max r 0, by simp⟩ - x ⟨v, by simp⟩
        map_add' x y := by simp; abel
        map_smul' c x := by simp; ring }, fun ω => rfl⟩
  refine fdd_eq_of_cov (hU u) (hU 0) (fun r => ?_) (fun r => ?_) (fun r r' => ?_) I
  · simp only [shiftPiece_apply]
    rw [integral_sub (hW.integrable _) (hW.integrable _), hW.mean, hW.mean, sub_zero]
  · simp only [shiftPiece_apply]
    rw [integral_sub (hW.integrable _) (hW.integrable _), hW.mean, hW.mean, sub_zero]
  · simp only [shiftPiece_apply]
    rw [hW.cov_incr, hW.cov_incr]
    have h1 := le_max_right r 0
    have h2 := le_max_right r' 0
    rw [hW.cov_nonneg (by linarith) (by linarith), hW.cov_nonneg (by linarith) hu,
      hW.cov_nonneg hu (by linarith), hW.cov_nonneg hu hu,
      hW.cov_nonneg (by linarith) (by linarith), hW.cov_nonneg (by linarith) le_rfl,
      hW.cov_nonneg le_rfl (by linarith), hW.cov_nonneg le_rfl le_rfl]
    have e1 : min (u + max r 0) u = u := min_eq_right (by linarith)
    have e2 : min u (u + max r' 0) = u := min_eq_left (by linarith)
    have e3 : min (max r 0) 0 = 0 := min_eq_right h1
    have e4 : min 0 (max r' 0) = 0 := min_eq_left h2
    simp only [zero_add, e1, e2, min_self, min_add_add_left]
    simp only [e3, e4]
    ring

/- Reversed windows over non-overlapping intervals are independent. -/
lemma indepFun_revPiece (hW : IsNoisePath P W σ) {t ℓ t' ℓ' : ℝ} (hℓ : 0 ≤ ℓ) (hℓ' : 0 ≤ ℓ')
    (hle : t ≤ t' - ℓ') :
    IndepFun (fun ω => revPiece (W ω) t ℓ) (fun ω => revPiece (W ω) t' ℓ') P := by
  apply indepFun_of_coe
  set U : ℝ → Ω → ℝ := fun r ω => revPiece (W ω) t ℓ r
  set V : ℝ → Ω → ℝ := fun r ω => revPiece (W ω) t' ℓ' r
  have hUV : IsGaussianProcess (Sum.elim U V) P := by
    refine hW.gauss.of_isGaussianProcess fun i => ?_
    rcases i with r | r
    · exact ⟨{t, t - clampTo ℓ r},
        { toFun x := x ⟨t, by simp⟩ - x ⟨t - clampTo ℓ r, by simp⟩
          map_add' x y := by simp; abel
          map_smul' c x := by simp; ring }, fun ω => rfl⟩
    · exact ⟨{t', t' - clampTo ℓ' r},
        { toFun x := x ⟨t', by simp⟩ - x ⟨t' - clampTo ℓ' r, by simp⟩
          map_add' x y := by simp; abel
          map_smul' c x := by simp; ring }, fun ω => rfl⟩
  have := IsGaussianProcess.indepFun_of_covariance_eq_zero hUV
    (fun r => ((hW.aemeasurable_eval _).sub (hW.aemeasurable_eval _)))
    (fun r => ((hW.aemeasurable_eval _).sub (hW.aemeasurable_eval _))) (fun r r' => ?_)
  · exact this
  · simp only [U, V, revPiece_apply]
    rw [hW.cov_incr, hW.cov]
    rw [hW.cov, hW.cov, hW.cov]
    have hc := clampTo_nonneg ℓ r
    have hc' := clampTo_nonneg ℓ' r'
    have hcl := clampTo_le hℓ r
    have hcl' := clampTo_le hℓ' r'
    -- all four minima equal the first argument
    have m1 : min (max t 0) (max t' 0) = max t 0 := min_eq_left (max_le_max (by linarith) le_rfl)
    have m2 : min (max t 0) (max (t' - clampTo ℓ' r') 0) = max t 0 :=
      min_eq_left (max_le_max (by linarith) le_rfl)
    have m3 : min (max (t - clampTo ℓ r) 0) (max t' 0) = max (t - clampTo ℓ r) 0 :=
      min_eq_left (max_le_max (by linarith) le_rfl)
    have m4 : min (max (t - clampTo ℓ r) 0) (max (t' - clampTo ℓ' r') 0) =
        max (t - clampTo ℓ r) 0 := min_eq_left (max_le_max (by linarith) le_rfl)
    rw [m1, m2, m3, m4]
    ring

/- The path up to `u` and the increments after `u` are independent. -/
lemma indepFun_stop_shift (hW : IsNoisePath P W σ) {u : ℝ} (hu : 0 ≤ u) :
    IndepFun (fun ω => stopPiece (W ω) u) (fun ω => shiftPiece (W ω) u) P := by
  apply indepFun_of_coe
  set U : ℝ → Ω → ℝ := fun r ω => stopPiece (W ω) u r
  set V : ℝ → Ω → ℝ := fun r ω => shiftPiece (W ω) u r
  have hUV : IsGaussianProcess (Sum.elim U V) P := by
    refine hW.gauss.of_isGaussianProcess fun i => ?_
    rcases i with r | r
    · exact ⟨{clampTo u r},
        { toFun x := x ⟨clampTo u r, by simp⟩
          map_add' x y := by simp
          map_smul' c x := by simp }, fun ω => rfl⟩
    · exact ⟨{u + max r 0, u},
        { toFun x := x ⟨u + max r 0, by simp⟩ - x ⟨u, by simp⟩
          map_add' x y := by simp; abel
          map_smul' c x := by simp; ring }, fun ω => rfl⟩
  have := IsGaussianProcess.indepFun_of_covariance_eq_zero hUV
    (fun r => hW.aemeasurable_eval _)
    (fun r => ((hW.aemeasurable_eval _).sub (hW.aemeasurable_eval _))) (fun r r' => ?_)
  · exact this
  · simp only [U, V, stopPiece_apply, shiftPiece_apply]
    have e : (fun ω => W ω (u + max r' 0) - W ω u) =
        (fun ω => W ω (u + max r' 0)) - (fun ω => W ω u) := rfl
    rw [e, covariance_sub_right (hW.memLp _) (hW.memLp _) (hW.memLp _)]
    have hc := clampTo_nonneg u r
    have hcl := clampTo_le hu r
    have h2 := le_max_right r' 0
    rw [hW.cov_nonneg hc (by linarith), hW.cov_nonneg hc hu, min_eq_left (by linarith),
      min_eq_left hcl]
    ring

end IsNoisePath

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/-!
# A strong law for sequences that are independent within residue classes
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
lemma sum_range_mul_eq (f : ℕ → ℝ) (m N : ℕ) :
    ∑ i ∈ Finset.range (m * N), f i = ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range N, f
        (m * j + r) := by
  rw [Finset.sum_comm]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show m * (N + 1) = m * N + m by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/- **Strong law within residue classes.** A nonnegative identically distributed integrable
sequence whose terms are pairwise independent within each residue class modulo `m` satisfies
the strong law of large numbers. -/
theorem slln_residue {Y : ℕ → Ω → ℝ} {m : ℕ} (hm : 0 < m) (hY0 : ∀ i ω, 0 ≤ Y i ω)
    (hint : Integrable (Y 0) P)
    (hind : ∀ i j, i ≠ j → i % m = j % m → IndepFun (Y i) (Y j) P)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω) atTop
      (𝓝 (∫ ω, Y 0 ω ∂P)) := by
  set μ := ∫ ω, Y 0 ω ∂P
  have hres : ∀ r : ℕ, r < m → ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
      ∑ j ∈ Finset.range N, Y (m * j + r) ω) atTop (𝓝 μ) := by
    intro r hr
    have hidZ : ∀ j, IdentDistrib (Y (m * j + r)) (Y (m * 0 + r)) P P :=
      fun j => (hid _).trans (hid _).symm
    have hintZ : Integrable (Y (m * 0 + r)) P := (hid _).integrable_iff.2 hint
    have hpw : Pairwise (fun j k => IndepFun (Y (m * j + r)) (Y (m * k + r)) P) := by
      intro j k hjk
      apply hind
      · intro h
        apply hjk
        have : m * j = m * k := by omega
        exact Nat.eq_of_mul_eq_mul_left hm this
      · simp [Nat.add_mod]
    have := ProbabilityTheory.strong_law_ae (fun j => Y (m * j + r)) hintZ hpw hidZ
    have hmean : ∫ ω, Y (m * 0 + r) ω ∂P = μ := (hid _).integral_eq
    rw [hmean] at this
    filter_upwards [this] with ω hω
    simpa [smul_eq_mul] using hω
  have hall : ∀ᵐ ω ∂P, ∀ r : ℕ, r < m → Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
      ∑ j ∈ Finset.range N, Y (m * j + r) ω) atTop (𝓝 μ) := by
    refine ae_all_iff.2 fun r => ?_
    by_cases hr : r < m
    · filter_upwards [hres r hr] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h => absurd h hr
  filter_upwards [hall] with ω hω
  set S : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, Y i ω with hS
  have hmono : Monotone S := by
    intro a b hab
    simp only [hS]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hab)
      fun i _ _ => hY0 i ω
  have hS0 : ∀ n, 0 ≤ S n := fun n => Finset.sum_nonneg fun i _ => hY0 i ω
  -- along multiples of `m`
  have hmul : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * S (m * N)) atTop (𝓝 (m * μ)) := by
    have : Tendsto (fun N : ℕ => ∑ r ∈ Finset.range m, (N : ℝ)⁻¹ *
        ∑ j ∈ Finset.range N, Y (m * j + r) ω) atTop (𝓝 (∑ r ∈ Finset.range m, μ)) :=
      tendsto_finsetSum _ fun r hr => hω r (Finset.mem_range.1 hr)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    refine this.congr fun N => ?_
    simp only [hS, sum_range_mul_eq, Finset.mul_sum]
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  -- squeeze
  have hlow : Tendsto (fun n : ℕ => S (m * (n / m)) / ((m : ℝ) * ((n / m : ℕ) + 1))) atTop
      (𝓝 μ) := by
    have hdiv : Tendsto (fun n : ℕ => n / m) atTop atTop :=
      Nat.tendsto_div_const_atTop hm.ne'
    have h1 : Tendsto (fun N : ℕ => S (m * N) / ((m : ℝ) * (N + 1))) atTop (𝓝 μ) := by
      have h2 : Tendsto (fun N : ℕ => ((N : ℝ)⁻¹ * S (m * N)) * ((N : ℝ) / (N + 1)) / m) atTop
          (𝓝 (m * μ * 1 / m)) := by
        refine (hmul.mul ?_).div_const _
        have := tendsto_natCast_div_add_atTop (𝕜 := ℝ) (1 : ℝ)
        simpa using this
      rw [show m * μ * 1 / m = μ by field_simp] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      field_simp
    exact h1.comp hdiv
  have hhigh : Tendsto (fun n : ℕ => S (m * (n / m + 1)) / ((m : ℝ) * (n / m : ℕ))) atTop
      (𝓝 μ) := by
    have hdiv : Tendsto (fun n : ℕ => n / m) atTop atTop :=
      Nat.tendsto_div_const_atTop hm.ne'
    have h1 : Tendsto (fun N : ℕ => S (m * (N + 1)) / ((m : ℝ) * N)) atTop (𝓝 μ) := by
      have hmul' : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)⁻¹ * S (m * (N + 1))) atTop
          (𝓝 (m * μ)) := hmul.comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun N : ℕ => (((N + 1 : ℕ) : ℝ)⁻¹ * S (m * (N + 1))) *
          (((N : ℝ) + 1) / N) / m) atTop (𝓝 (m * μ * 1 / m)) := by
        refine (hmul'.mul ?_).div_const _
        have : Tendsto (fun N : ℕ => 1 + 1 / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
        rw [add_zero] at this
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with N hN
        have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
        field_simp
      rw [show m * μ * 1 / m = μ by field_simp] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      push_cast
      field_simp
    exact h1.comp hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_ge_atTop m] with n hn
    have hN : m * (n / m) ≤ n := Nat.mul_div_le n m
    have hlt : (n : ℝ) < m * ((n / m : ℕ) + 1) := by
      have : n < m * (n / m + 1) := by
        have := Nat.lt_mul_div_succ n hm
        linarith
      exact_mod_cast this
    have hnpos : (0 : ℝ) < n := by
      have : 0 < n := lt_of_lt_of_le hm hn
      exact_mod_cast this
    rw [div_eq_inv_mul]
    calc ((m : ℝ) * ((n / m : ℕ) + 1))⁻¹ * S (m * (n / m)) ≤ (n : ℝ)⁻¹ * S (m * (n / m)) := by
          gcongr
          · exact hS0 _
      _ ≤ (n : ℝ)⁻¹ * S n := by gcongr; exact hmono hN
  · filter_upwards [eventually_ge_atTop m] with n hn
    have hN : n ≤ m * (n / m + 1) := by
      have := Nat.lt_mul_div_succ n hm
      omega
    have hle : ((m : ℝ) * (n / m : ℕ)) ≤ n := by exact_mod_cast Nat.mul_div_le n m
    have hpos : (0 : ℝ) < m * (n / m : ℕ) := by
      have : 1 ≤ n / m := (Nat.one_le_div_iff hm).2 hn
      have : (1 : ℝ) ≤ (n / m : ℕ) := by exact_mod_cast this
      positivity
    rw [div_eq_inv_mul]
    calc (n : ℝ)⁻¹ * S n ≤ (n : ℝ)⁻¹ * S (m * (n / m + 1)) := by
          gcongr; exact hmono hN
      _ ≤ ((m : ℝ) * (n / m : ℕ))⁻¹ * S (m * (n / m + 1)) := by
          gcongr
          exact hS0 _

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/-!
# Strong law for window functionals of the noise
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/-! ### From discrete to continuous Cesàro averages -/

lemma cesaro_of_discrete {F : ℝ → ℝ} (hF : Continuous F) (hF0 : ∀ t, 0 ≤ F t) {L : ℝ}
    (hL : 0 ≤ L) {μ : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      ∫ t in (L + k)..(L + k + 1), F t) atTop (𝓝 μ)) :
    Tendsto (cesaro F) atTop (𝓝 μ) := by
  set S : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, ∫ t in (L + k)..(L + k + 1), F t with hS
  have hSint : ∀ n : ℕ, S n = ∫ t in L..(L + n), F t := by
    intro n
    have := intervalIntegral.sum_integral_adjacent_intervals (f := F) (μ := volume)
      (a := fun k : ℕ => L + k) (n := n) fun k _ => hF.intervalIntegrable _ _
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] at this
    rw [hS]
    simpa [add_assoc] using this
  have hInt0 : ∀ a b : ℝ, a ≤ b → 0 ≤ ∫ t in a..b, F t := fun a b hab =>
    intervalIntegral.integral_nonneg hab fun t _ => hF0 t
  have hmono : ∀ a b c : ℝ, a ≤ b → b ≤ c → ∫ t in a..b, F t ≤ ∫ t in a..c, F t := by
    intro a b c hab hbc
    have := intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable (μ := volume)
      a b) (hF.intervalIntegrable b c)
    have := hInt0 b c hbc
    linarith
  -- discrete bounds
  have hlow : Tendsto (fun N : ℕ => S N / (L + N + 1)) atTop (𝓝 μ) := by
    have h1 : Tendsto (fun N : ℕ => ((N : ℝ)⁻¹ * S N) * ((N : ℝ) / (N + (L + 1)))) atTop
        (𝓝 (μ * 1)) := h.mul (tendsto_natCast_div_add_atTop (L + 1))
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    field_simp
    ring_nf
  have hhigh : Tendsto (fun N : ℕ => S (N + 1) / (L + N)) atTop (𝓝 μ) := by
    have h' : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)⁻¹ * S (N + 1)) atTop (𝓝 μ) :=
      h.comp (tendsto_add_atTop_nat 1)
    have hr : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / (L + N)) atTop (𝓝 1) := by
      have : Tendsto (fun N : ℕ => (1 + 1 / (N : ℝ)) / (1 + L / N)) atTop
          (𝓝 ((1 + 0) / (1 + L * 0))) := by
        refine (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).div
          (tendsto_const_nhds.add ?_) (by norm_num)
        have h3 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul L
        refine h3.congr fun N => ?_
        rw [mul_one_div]
      simp only [add_zero, mul_zero, div_one] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      have : L + N ≠ 0 := by positivity
      field_simp
      ring
    have := h'.mul hr
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : L + N ≠ 0 := by positivity
    push_cast
    field_simp
  -- the floor
  set N : ℝ → ℕ := fun T => ⌊T - L⌋₊ with hN
  have hNt : Tendsto N atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_atTop_add_const_right _ (-L) tendsto_id)
  have hA : Tendsto (fun T => T⁻¹ * ∫ t in L..T, F t) atTop (𝓝 μ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlow.comp hNt) (hhigh.comp hNt) ?_ ?_
    · filter_upwards [eventually_ge_atTop (L + 1)] with T hT
      have hTL : 0 ≤ T - L := by linarith
      have h1 : (N T : ℝ) ≤ T - L := Nat.floor_le hTL
      have h2 : T - L < N T + 1 := Nat.lt_floor_add_one _
      have hT0 : 0 < T := by linarith
      simp only [Function.comp_apply]
      rw [hSint, div_eq_inv_mul]
      calc (L + (N T : ℝ) + 1)⁻¹ * ∫ t in L..(L + N T), F t ≤ T⁻¹ * ∫ t in L..(L + N T), F t := by
            gcongr
            · exact hInt0 _ _ (by linarith [(N T).cast_nonneg (α := ℝ)])
            · linarith
        _ ≤ T⁻¹ * ∫ t in L..T, F t := by
            gcongr
            exact hmono _ _ _ (by linarith [(N T).cast_nonneg (α := ℝ)]) (by linarith)
    · filter_upwards [eventually_ge_atTop (L + 1)] with T hT
      have hTL : 0 ≤ T - L := by linarith
      have h1 : (N T : ℝ) ≤ T - L := Nat.floor_le hTL
      have h2 : T - L < N T + 1 := Nat.lt_floor_add_one _
      have hN1 : (1 : ℝ) ≤ N T := by
        have : 1 ≤ N T := Nat.le_floor (by push_cast; linarith)
        exact_mod_cast this
      simp only [Function.comp_apply]
      rw [hSint, div_eq_inv_mul]
      push_cast
      calc T⁻¹ * ∫ t in L..T, F t ≤ T⁻¹ * ∫ t in L..(L + (N T + 1)), F t := by
            gcongr
            · exact inv_nonneg.2 (by linarith)
            · exact hmono _ _ _ (by linarith) (by linarith)
        _ ≤ (L + N T)⁻¹ * ∫ t in L..(L + (N T + 1)), F t := by
            gcongr
            · exact hInt0 _ _ (by linarith)
            · linarith
  have h0 : Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..L, F t) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul_const (∫ t in (0 : ℝ)..L, F t)
  have := h0.add hA
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  simp only [cesaro]
  rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _)
    (hF.intervalIntegrable _ _)]

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/-!
# Strong law for window functionals of the noise path
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
lemma continuous_revPiece_t (w : C(ℝ, ℝ)) (L : ℝ) : Continuous (fun t => revPiece w t L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hc := continuous_clampTo L
  have h : Continuous (fun p : ℝ × ℝ => w p.1 - w (p.1 - clampTo L p.2)) := by
    have := w.continuous
    fun_prop
  exact h

/- Sub-window `v ↦ ρ (1 - u + clamp v) - ρ (1 - u)`. -/
noncomputable def subPiece (ρ : C(ℝ, ℝ)) (L u : ℝ) : C(ℝ, ℝ) :=
  ⟨fun v => ρ (1 - u + clampTo L v) - ρ (1 - u), by
    have := continuous_clampTo L
    fun_prop⟩

lemma continuous_subPiece (L : ℝ) : Continuous (fun p : C(ℝ, ℝ) × ℝ => subPiece p.1 L p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hc := continuous_clampTo L
  have hev : Continuous (fun p : C(ℝ, ℝ) × ℝ => p.1 p.2) := continuous_eval
  have h1 : Continuous (fun q : (C(ℝ, ℝ) × ℝ) × ℝ => q.1.1 (1 - q.1.2 + clampTo L q.2)) :=
    hev.comp (continuous_fst.fst.prodMk ((continuous_const.sub continuous_fst.snd).add
      (hc.comp continuous_snd)))
  have h2 : Continuous (fun q : (C(ℝ, ℝ) × ℝ) × ℝ => q.1.1 (1 - q.1.2)) :=
    hev.comp (continuous_fst.fst.prodMk (continuous_const.sub continuous_fst.snd))
  exact h1.sub h2

lemma subPiece_revPiece (w : C(ℝ, ℝ)) {L : ℝ} (hL : 0 ≤ L) (T : ℝ) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) : subPiece (revPiece w T (L + 1)) L u = revPiece w (T - 1 + u) L := by
  ext v
  have hc0 := clampTo_nonneg L v
  have hcL := clampTo_le hL v
  simp only [subPiece, revPiece, ContinuousMap.coe_mk]
  rw [clampTo_of_mem (ℓ := L + 1) (r := 1 - u + clampTo L v) (by linarith) (by linarith),
    clampTo_of_mem (ℓ := L + 1) (r := 1 - u) (by linarith) (by linarith)]
  ring_nf

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma measurable_eval₂ {W : Ω → C(ℝ, ℝ)} (hW : Measurable W) :
    Measurable (fun p : ℝ × Ω => W p.2 p.1) := by
  have hev : Measurable (fun p : C(ℝ, ℝ) × ℝ => p.1 p.2) := continuous_eval.measurable
  exact hev.comp ((hW.comp measurable_snd).prodMk measurable_fst)

lemma measurable_revPiece₂ {W : Ω → C(ℝ, ℝ)} (hW : Measurable W) (L : ℝ) :
    Measurable (fun p : ℝ × Ω => revPiece (W p.2) p.1 L) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro r
  simp only [revPiece_apply]
  have h := measurable_eval₂ hW
  exact h.sub (h.comp ((measurable_fst.sub_const _).prodMk measurable_snd))

/- **Strong law for window functionals.** For a noise path `W`, a window length `L > 0` and a
nonnegative continuous functional `g`, the Cesàro averages of `g` applied to the reversed windows
`r ↦ W t - W (t - r)` converge a.s. to the mean of `g` applied to the path stopped at `L`. -/
theorem window_slln {W : Ω → C(ℝ, ℝ)} {σ : ℝ} (hW : IsNoisePath P W σ) {L : ℝ} (hL : 0 < L)
    {g : C(ℝ, ℝ) → ℝ} (hg : Continuous g) (hg0 : ∀ ρ, 0 ≤ g ρ)
    (hint : Integrable (fun ω => g (stopPiece (W ω) L)) P) :
    ∀ᵐ ω ∂P, Tendsto (cesaro (fun t => g (revPiece (W ω) t L))) atTop
      (𝓝 (∫ ω, g (stopPiece (W ω) L) ∂P)) := by
  set μg := ∫ ω, g (stopPiece (W ω) L) ∂P
  set F : ℝ → Ω → ℝ := fun t ω => g (revPiece (W ω) t L) with hF
  have hFc : ∀ ω, Continuous (fun t => F t ω) := fun ω => hg.comp (continuous_revPiece_t _ L)
  have hFm : Measurable (fun p : ℝ × Ω => F p.1 p.2) :=
    hg.measurable.comp (measurable_revPiece₂ hW.meas L)
  have hF0 : ∀ t ω, 0 ≤ F t ω := fun t ω => hg0 _
  -- laws of the windows
  have hlawF : ∀ t, L ≤ t → P.map (fun ω => revPiece (W ω) t L) =
      P.map (fun ω => stopPiece (W ω) L) := fun t ht => hW.map_revPiece hL.le ht
  have hFint : ∀ t, L ≤ t → Integrable (F t) P ∧ ∫ ω, F t ω ∂P = μg := by
    intro t ht
    have hid : IdentDistrib (fun ω => revPiece (W ω) t L) (fun ω => stopPiece (W ω) L) P P :=
      ⟨(measurable_revPiece hW.meas t L).aemeasurable,
        (measurable_stopPiece hW.meas L).aemeasurable, hlawF t ht⟩
    have hid' := hid.comp hg.measurable
    exact ⟨hid'.integrable_iff.2 hint, hid'.integral_eq⟩
  -- the discrete sequence
  set Y : ℕ → Ω → ℝ := fun n ω => ∫ t in (L + n)..(L + n + 1), F t ω with hY
  set piece : ℕ → Ω → C(ℝ, ℝ) := fun n ω => revPiece (W ω) (L + n + 1) (L + 1) with hpiece
  set Ψ : C(ℝ, ℝ) → ℝ := fun ρ => ∫ u in (0 : ℝ)..1, g (subPiece ρ L u) with hΨ
  have hΨc : Continuous Ψ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun ρ u => g (subPiece ρ L u)) (by exact hg.comp (continuous_subPiece L))
      continuous_const
  have hYΨ : ∀ n, Y n = Ψ ∘ piece n := by
    intro n
    funext ω
    simp only [hY, Function.comp_apply, hpiece, hΨ]
    have hsub := intervalIntegral.integral_comp_add_left (fun t => F t ω) (L + n) (a := 0) (b := 1)
    simp only [add_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    simp only [hF]
    rw [subPiece_revPiece (W ω) hL.le _ hu.1 hu.2]
    ring_nf
  have hpm : ∀ n, Measurable (piece n) := fun n => measurable_revPiece hW.meas _ _
  have hlawp : ∀ n, P.map (piece n) = P.map (fun ω => stopPiece (W ω) (L + 1)) := by
    intro n
    exact hW.map_revPiece (by linarith) (by have := (n.cast_nonneg (α := ℝ)); linarith)
  have hid : ∀ n, IdentDistrib (Y n) (Y 0) P P := by
    intro n
    rw [hYΨ n, hYΨ 0]
    exact (IdentDistrib.mk (hpm n).aemeasurable (hpm 0).aemeasurable
      ((hlawp n).trans (hlawp 0).symm)).comp hΨc.measurable
  set m : ℕ := ⌈L⌉₊ + 1 with hm
  have hind : ∀ i j, i ≠ j → i % m = j % m → IndepFun (Y i) (Y j) P := by
    have key : ∀ i j, i < j → i % m = j % m → IndepFun (Y i) (Y j) P := by
      intro i j hij hmod
      have hgap : i + m ≤ j := by
        have h1 : m ∣ j - i := (Nat.modEq_iff_dvd' hij.le).1 hmod
        obtain ⟨k, hk⟩ := h1
        have : k ≠ 0 := by
          rintro rfl
          omega
        have : m ≤ j - i := by rw [hk]; exact Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero this)
        omega
      have hgapR : (L + i + 1 : ℝ) ≤ (L + j + 1) - (L + 1) := by
        have h1 : ((i + m : ℕ) : ℝ) ≤ j := by exact_mod_cast hgap
        have h2 : L ≤ (⌈L⌉₊ : ℝ) := Nat.le_ceil L
        push_cast [hm] at h1
        linarith
      rw [hYΨ i, hYΨ j]
      exact (hW.indepFun_revPiece (by linarith) (by linarith) hgapR).comp hΨc.measurable
        hΨc.measurable
    intro i j hij hmod
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h hmod
    · exact (key j i h hmod.symm).symm
  -- integrability and mean of `Y 0`
  set μT := volume.restrict (Set.Ioc L (L + 1)) with hμT
  have : IsFiniteMeasure μT := by rw [hμT]; exact isFiniteMeasure_restrict.2 (by simp)
  have hprod : Integrable (fun p : ℝ × Ω => F p.1 p.2) (μT.prod P) := by
    rw [integrable_prod_iff hFm.aestronglyMeasurable]
    have hae : ∀ᵐ t ∂μT, t ∈ Set.Ioc L (L + 1) := ae_restrict_mem measurableSet_Ioc
    constructor
    · filter_upwards [hae] with t ht
      exact (hFint t ht.1.le).1
    · refine (integrable_const μg).congr ?_
      filter_upwards [hae] with t ht
      simp only [Real.norm_eq_abs, abs_of_nonneg (hF0 t _)]
      exact (hFint t ht.1.le).2.symm
  have hY0 : Y 0 = fun ω => ∫ t, F t ω ∂μT := by
    funext ω
    simp only [hY, Nat.cast_zero, add_zero, hμT]
    rw [intervalIntegral.integral_of_le (by linarith)]
  have hintY : Integrable (Y 0) P := by
    rw [hY0]; exact hprod.integral_prod_right
  have hmeanY : ∫ ω, Y 0 ω ∂P = μg := by
    rw [hY0, integral_integral_swap (by exact hprod.swap)]
    have hae : ∀ᵐ t ∂μT, t ∈ Set.Ioc L (L + 1) := ae_restrict_mem measurableSet_Ioc
    rw [integral_congr_ae (g := fun _ => μg) (by
      filter_upwards [hae] with t ht
      exact (hFint t ht.1.le).2)]
    simp [hμT]
  have hY0' : ∀ i ω, 0 ≤ Y i ω := fun i ω =>
    intervalIntegral.integral_nonneg (by linarith) fun t _ => hF0 t ω
  have hslln := slln_residue (by omega) hY0' hintY hind hid
  rw [hmeanY] at hslln
  filter_upwards [hslln] with ω hω
  exact cesaro_of_discrete (hFc ω) (fun t => hF0 t ω) hL.le hω

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/-!
# Deterministic sandwich lemma: one-sided window bounds plus the mean give weak convergence
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/- Cesàro averages of functions that are eventually ordered are eventually ordered, up to `ε`. -/
lemma cesaro_le_add_of_eventually {g₁ g₂ : ℝ → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    {T₀ : ℝ} (hT₀ : 0 ≤ T₀) (hle : ∀ t, T₀ ≤ t → g₁ t ≤ g₂ t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, cesaro g₁ T ≤ cesaro g₂ T + ε := by
  set C := ∫ t in (0 : ℝ)..T₀, |g₁ t - g₂ t|
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg hT₀ fun _ _ => abs_nonneg _
  filter_upwards [eventually_ge_atTop (T₀ + 1), eventually_ge_atTop (C / ε + 1)] with T hT hTC
  have hT0 : 0 < T := by linarith
  have hd : Continuous (fun t => g₁ t - g₂ t) := hg₁.sub hg₂
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hd.intervalIntegrable (μ := volume) 0 T₀) (hd.intervalIntegrable T₀ T)
  have h1 : ∫ t in (0 : ℝ)..T₀, (g₁ t - g₂ t) ≤ C :=
    (le_abs_self _).trans (intervalIntegral.abs_integral_le_integral_abs hT₀)
  have h2 : ∫ t in T₀..T, (g₁ t - g₂ t) ≤ 0 := by
    have := intervalIntegral.integral_mono_on (μ := volume) (f := fun t => g₁ t - g₂ t)
      (g := fun _ => (0 : ℝ))
      (by linarith : T₀ ≤ T) (hd.intervalIntegrable _ _) intervalIntegrable_const
      fun t ht => by have := hle t ht.1; linarith
    simpa using this
  suffices key : cesaro g₁ T - cesaro g₂ T ≤ ε by linarith
  rw [← cesaro_sub hg₁ hg₂]
  simp only [cesaro]
  rw [← hsplit]
  have hCT : T⁻¹ * C ≤ ε := by
    rw [inv_mul_le_iff₀ hT0]
    have := (div_le_iff₀ hε).1 (by linarith : C / ε ≤ T)
    linarith
  have : T⁻¹ * ((∫ t in (0 : ℝ)..T₀, (g₁ t - g₂ t)) + ∫ t in T₀..T, (g₁ t - g₂ t)) ≤ T⁻¹ * C := by
    gcongr
    linarith
  linarith

lemma cesaro_add {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) (t : ℝ) :
    cesaro (fun u => g u + h u) t = cesaro g t + cesaro h t := by
  simp only [cesaro]
  rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hh.intervalIntegrable _ _)]
  ring

lemma cesaro_const_mul {g : ℝ → ℝ} (a : ℝ) (t : ℝ) :
    cesaro (fun u => a * g u) t = a * cesaro g t := by
  simp only [cesaro]
  rw [intervalIntegral.integral_const_mul]
  ring

/- The ramp `clamp (M u - j, 0, 1)`. -/
noncomputable def ramp (M : ℝ) (j : ℝ) (u : ℝ) : ℝ := min 1 (max 0 (M * u - j))

lemma ramp_eq (M : ℝ) (hM : 0 < M) (j u : ℝ) :
    ramp M j u = M * (min u ((j + 1) / M) - min u (j / M)) := by
  unfold ramp
  rcases le_total u (j / M) with h1 | h1
  · have h2 : u ≤ (j + 1) / M := le_trans h1 (by gcongr; linarith)
    rw [min_eq_left h1, min_eq_left h2]
    have : M * u - j ≤ 0 := by
      rw [le_div_iff₀ hM] at h1; linarith
    rw [max_eq_left this, min_eq_right zero_le_one]
    ring
  · rcases le_total u ((j + 1) / M) with h2 | h2
    · rw [min_eq_left h2, min_eq_right h1]
      have h3 : 0 ≤ M * u - j := by rw [div_le_iff₀ hM] at h1; linarith
      have h4 : M * u - j ≤ 1 := by rw [le_div_iff₀ hM] at h2; linarith
      rw [max_eq_right h3, min_eq_right h4]
      field_simp
    · rw [min_eq_right h1, min_eq_right h2]
      have h4 : 1 ≤ M * u - j := by rw [div_le_iff₀ hM] at h2; linarith
      rw [max_eq_right (by linarith), min_eq_left h4]
      field_simp
      ring

lemma continuous_ramp (M j : ℝ) : Continuous (ramp M j) := by
  unfold ramp; fun_prop

lemma ramp_nonneg (M j u : ℝ) : 0 ≤ ramp M j u := le_min zero_le_one (le_max_left _ _)
lemma ramp_le_one (M j u : ℝ) : ramp M j u ≤ 1 := min_le_left _ _

/- **Sandwich lemma.** Let `x ≥ 0` be continuous, dominated after time `L + 1` by window
processes `h L`. Suppose the Cesàro averages of `(h L - q)⁺` converge to `a L q`, that
`a L q → ∫ (u - q)⁺ dν` as `L → ∞`, and that the Cesàro averages of `x` converge to `m` with
`∫ u dν ≤ m`. Then the Cesàro averages of `f ∘ x` converge to `∫ f dν` for every bounded
continuous `f`. -/
theorem sandwich {x : ℝ → ℝ} (hx : Continuous x) (hx0 : ∀ t, 0 ≤ x t)
    (h : ℕ → ℝ → ℝ) (hhc : ∀ L, Continuous (h L))
    (hxh : ∀ (L : ℕ) (t : ℝ), (L : ℝ) + 1 ≤ t → x t ≤ h L t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν0 : ∀ᵐ u ∂ν, 0 ≤ u) (hνi : Integrable id ν)
    (a : ℕ → ℚ → ℝ)
    (hlimL : ∀ (L : ℕ) (q : ℚ), 0 ≤ q →
      Tendsto (cesaro (fun t => max (h L t - q) 0)) atTop (𝓝 (a L q)))
    (hνlim : ∀ q : ℚ, 0 ≤ q → Tendsto (fun L => a L q) atTop (𝓝 (∫ u, max (u - q) 0 ∂ν)))
    {m : ℝ} (hmean : Tendsto (cesaro x) atTop (𝓝 m)) (hm : ∫ u, u ∂ν ≤ m) :
    ∀ f : ℝ →ᵇ ℝ, Tendsto (cesaro (fun t => f (x t))) atTop (𝓝 (∫ u, f u ∂ν)) := by
  have hint_pos : ∀ q : ℝ, Integrable (fun u => max (u - q) 0) ν := fun q =>
    ((hνi.sub (integrable_const q)).pos_part).congr (Eventually.of_forall fun u => rfl)
  have hmin_eq : ∀ q u : ℝ, min u q = u - max (u - q) 0 := by
    intro q u
    rcases le_total u q with h1 | h1
    · rw [min_eq_left h1, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h1, max_eq_left (by linarith)]; ring
  have hint_min : ∀ q : ℝ, Integrable (fun u => min u q) ν := fun q =>
    (hνi.sub (hint_pos q)).congr (Eventually.of_forall fun u => (hmin_eq q u).symm)
  -- Step 1: upper bound for `(x - q)⁺`
  have hstep1 : ∀ q : ℚ, 0 ≤ q → ∀ ε > 0, ∀ᶠ T in atTop,
      cesaro (fun t => max (x t - q) 0) T ≤ (∫ u, max (u - q) 0 ∂ν) + ε := by
    intro q hq ε hε
    obtain ⟨L, hL⟩ := ((hνlim q hq).eventually (gt_mem_nhds
      (show _ < (∫ u, max (u - q) 0 ∂ν) + ε / 3 by linarith))).exists
    have hc1 : Continuous (fun t => max (x t - q) 0) := (hx.sub continuous_const).max
      continuous_const
    have hc2 : Continuous (fun t => max (h L t - q) 0) := ((hhc L).sub continuous_const).max
      continuous_const
    filter_upwards [cesaro_le_add_of_eventually hc1 hc2 (by positivity : (0 : ℝ) ≤ L + 1)
        (fun t ht => max_le_max (by linarith [hxh L t ht]) le_rfl) (by positivity : 0 < ε / 3),
      (hlimL L q hq).eventually (gt_mem_nhds (show a L q < a L q + ε / 3 by linarith))]
      with T h1 h2
    linarith
  -- Step 2: `min (x, q)` converges
  have hstep2 : ∀ q : ℚ, 0 ≤ q →
      Tendsto (cesaro (fun t => min (x t) q)) atTop (𝓝 (∫ u, min u q ∂ν)) := by
    intro q hq
    have hdecomp : ∀ u : ℝ, 0 ≤ u → min u q = u - max (u - q) 0 := by
      intro u _
      rcases le_total u q with h1 | h1
      · rw [min_eq_left h1, max_eq_right (by linarith)]; ring
      · rw [min_eq_right h1, max_eq_left (by linarith)]; ring
    have hνmin : ∫ u, min u q ∂ν = (∫ u, u ∂ν) - ∫ u, max (u - q) 0 ∂ν := by
      rw [← integral_sub (μ := ν) (f := fun u : ℝ => u) (g := fun u => max (u - q) 0) hνi
        (hint_pos q)]
      exact integral_congr_ae (Eventually.of_forall fun u => hmin_eq q u)
    have hcx : Continuous (fun t => min (x t) q) := hx.min continuous_const
    rw [tendsto_order]
    constructor
    · intro b hb
      -- `cesaro (min x q) = cesaro x - cesaro (x - q)⁺`
      have hgap : 0 < (∫ u, min u q ∂ν) - b := by linarith
      have hε := hstep1 q hq ((∫ u, min u q ∂ν - b) / 2) (by linarith)
      have hm' := hmean.eventually (lt_mem_nhds
        (show m - ((∫ u, min u q ∂ν) - b) / 2 < m by linarith))
      filter_upwards [hε, hm'] with T h1 h2
      have heq : cesaro (fun t => min (x t) q) T =
          cesaro x T - cesaro (fun t => max (x t - q) 0) T := by
        rw [← cesaro_sub (g := x) (h := fun t => max (x t - q) 0) hx
          ((hx.sub continuous_const).max continuous_const)]
        simp only [cesaro]
        congr 1
        exact intervalIntegral.integral_congr fun t _ => hdecomp (x t) (hx0 t)
      rw [heq]
      linarith
    · intro b hb
      -- choose `L` with `a L 0 - a L q` close to the limit
      have hlim0 := hνlim 0 le_rfl
      have hlimq := hνlim q hq
      have hint0 : ∫ u, max (u - ((0 : ℚ) : ℝ)) 0 ∂ν = ∫ u, u ∂ν :=
        integral_congr_ae (by filter_upwards [hν0] with u hu; simp [max_eq_left hu])
      rw [hint0] at hlim0
      have hdiff : Tendsto (fun L => a L 0 - a L q) atTop
          (𝓝 ((∫ u, u ∂ν) - ∫ u, max (u - q) 0 ∂ν)) := hlim0.sub hlimq
      rw [← hνmin] at hdiff
      obtain ⟨L, hL⟩ := (hdiff.eventually (gt_mem_nhds
        (show (∫ u, min u q ∂ν) < (∫ u, min u q ∂ν) +
            (b - ∫ u, min u q ∂ν) / 3 by linarith))).exists
      have hcL : Continuous (fun t => h L t - max (h L t - q) 0) :=
        (hhc L).sub (((hhc L).sub continuous_const).max continuous_const)
      have hcL0 : Continuous (fun t => max (h L t - ((0 : ℚ) : ℝ)) 0) :=
        ((hhc L).sub continuous_const).max continuous_const
      have hcLq : Continuous (fun t => max (h L t - q) 0) :=
        ((hhc L).sub continuous_const).max continuous_const
      have hle : ∀ t, (L : ℝ) + 1 ≤ t → min (x t) q ≤ max (h L t - ((0 : ℚ) : ℝ)) 0 -
          max (h L t - q) 0 := by
        intro t ht
        have hxt := hxh L t ht
        have h0 : 0 ≤ h L t := le_trans (hx0 t) hxt
        simp only [Rat.cast_zero, sub_zero, max_eq_left h0]
        rw [← hdecomp (h L t) h0]
        exact min_le_min hxt le_rfl
      have hconv : Tendsto (cesaro (fun t => max (h L t - ((0 : ℚ) : ℝ)) 0 - max (h L t - q) 0))
          atTop (𝓝 (a L 0 - a L q)) := by
        refine ((hlimL L 0 le_rfl).sub (hlimL L q hq)).congr fun T => ?_
        rw [cesaro_sub hcL0 hcLq]
      filter_upwards [cesaro_le_add_of_eventually (g₂ := fun t => max (h L t - ((0 : ℚ) : ℝ)) 0 -
          max (h L t - q) 0) hcx (hcL0.sub hcLq) (by positivity) hle
          (show 0 < (b - ∫ u, min u q ∂ν) / 3 by linarith),
        hconv.eventually (gt_mem_nhds (show a L 0 - a L q < a L 0 - a L q +
          (b - ∫ u, min u q ∂ν) / 3 by linarith))] with T h1 h2
      linarith
  -- Step 3: approximation
  intro f
  rw [Metric.tendsto_atTop]
  intro η hη
  set Mf := ‖f‖
  have hMf : 0 ≤ Mf := norm_nonneg f
  set ε : ℝ := η / (8 * (Mf + 1)) with hε
  have hε0 : 0 < ε := by positivity
  -- tightness: a natural `R` with `∫ min u R - min u (R-1) ≤ ε`
  obtain ⟨R, hR1, hRtail⟩ : ∃ R : ℕ, 1 ≤ R ∧
      ∫ u, (min u R - min u ((R : ℝ) - 1)) ∂ν ≤ ε := by
    have htail : Tendsto (fun R : ℕ => ∫ u, (min u (R : ℝ) - min u ((R : ℝ) - 1)) ∂ν)
        atTop (𝓝 0) := by
      have := tendsto_integral_of_dominated_convergence (μ := ν)
        (F := fun (R : ℕ) u => min u (R : ℝ) - min u ((R : ℝ) - 1)) (f := fun _ => 0)
        (fun _ => 1) (fun R => ((continuous_id.min continuous_const).sub
          (continuous_id.min continuous_const)).aestronglyMeasurable) (integrable_const 1)
        (fun R => Eventually.of_forall fun u => by
          simp only [Real.norm_eq_abs]
          rw [abs_le]
          constructor
          · have := min_le_min_left u (show (R : ℝ) - 1 ≤ R by linarith); linarith
          · rcases le_total u ((R : ℝ) - 1) with h1 | h1
            · rw [min_eq_left h1, min_eq_left (by linarith)]; linarith
            · rw [min_eq_right h1]; linarith [min_le_right u (R : ℝ)])
        (Eventually.of_forall fun u => by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop (⌈u⌉₊ + 1)] with R hR
          have : u ≤ (R : ℝ) - 1 := by
            have h1 : (⌈u⌉₊ : ℝ) + 1 ≤ R := by exact_mod_cast hR
            linarith [Nat.le_ceil u]
          rw [min_eq_left this, min_eq_left (by linarith)]
          ring)
      simpa using this
    obtain ⟨R, hR⟩ := ((htail.eventually (ge_mem_nhds hε0)).and (eventually_ge_atTop 1)).exists
    exact ⟨R, hR.2, hR.1⟩
  set χ : ℝ → ℝ := fun u => min u R - min u ((R : ℝ) - 1) with hχ
  have hχc : Continuous χ := (continuous_id.min continuous_const).sub
    (continuous_id.min continuous_const)
  have hχ0 : ∀ u, 0 ≤ χ u := fun u => by
    have := min_le_min_left u (show (R : ℝ) - 1 ≤ R by linarith); simp only [hχ]; linarith
  have hχR : ∀ u, (R : ℝ) ≤ u → χ u = 1 := fun u hu => by
    simp only [hχ]; rw [min_eq_right hu, min_eq_right (by linarith)]; ring
  -- uniform continuity of `f` on `[0, R]`
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := R)).uniformContinuousOn_of_continuous
    f.continuous.continuousOn
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε0
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  have hM0 : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hMδ : 1 / (M : ℝ) < δ := by
    rw [div_lt_iff₀ hM0]; rw [div_lt_iff₀ hδ0] at hM; linarith
  set N : ℕ := R * M with hN
  -- the interpolant
  set Δ : ℕ → ℝ := fun j => f (((j : ℝ) + 1) / M) - f ((j : ℝ) / M) with hΔ
  set g : ℝ → ℝ := fun u => f 0 + ∑ j ∈ Finset.range N, Δ j * ramp M j u with hg
  have hsumc : ∀ (z : ℝ → ℝ), Continuous z →
      Continuous (fun t => ∑ j ∈ Finset.range N, Δ j * ramp M j (z t)) := fun z hz =>
    continuous_finsetSum _ fun j _ =>
      (continuous_const.mul ((continuous_ramp _ _).comp hz) : Continuous fun t => Δ j * ramp M j
          (z t))
  have hgc : Continuous g := continuous_const.add (hsumc id continuous_id)
  -- the interpolant is in the convergence class
  have hgconv : Tendsto (cesaro (fun t => g (x t))) atTop (𝓝 (∫ u, g u ∂ν)) := by
    have hrampconv : ∀ j : ℕ, Tendsto (cesaro (fun t => ramp M j (x t))) atTop
        (𝓝 (∫ u, ramp M j u ∂ν)) := by
      intro j
      have hq1 : (0 : ℚ) ≤ ((j : ℚ) + 1) / M := by positivity
      have hq0 : (0 : ℚ) ≤ (j : ℚ) / M := by positivity
      have h1 := hstep2 _ hq1
      have h0 := hstep2 _ hq0
      push_cast at h1 h0
      have := (h1.sub h0).const_mul (M : ℝ)
      have hfun : ∀ u, ramp M j u = M * (min u (((j : ℝ) + 1) / M) - min u ((j : ℝ) / M)) :=
        fun u => ramp_eq M hM0 j u
      have hint : ∫ u, ramp M j u ∂ν = M * ((∫ u, min u (((j : ℝ) + 1) / M) ∂ν) -
          ∫ u, min u ((j : ℝ) / M) ∂ν) := by
        rw [← integral_sub (hint_min _) (hint_min _), ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun u => hfun u)
      rw [hint]
      refine this.congr fun T => ?_
      rw [← cesaro_sub (hx.min continuous_const) (hx.min continuous_const), ← cesaro_const_mul]
      simp only [cesaro]
      congr 1
      exact intervalIntegral.integral_congr fun t _ => (hfun (x t)).symm
    have hsum : Tendsto (fun T => ∑ j ∈ Finset.range N, Δ j * cesaro (fun t => ramp M j (x t)) T)
        atTop (𝓝 (∑ j ∈ Finset.range N, Δ j * ∫ u, ramp M j u ∂ν)) :=
      tendsto_finsetSum _ fun j _ => (hrampconv j).const_mul _
    have hint_ramp : ∀ j : ℕ, Integrable (fun u => Δ j * ramp M j u) ν := fun j =>
      ((integrable_const 1).mono' (continuous_ramp _ _).aestronglyMeasurable
        (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_of_nonneg
              (ramp_nonneg _ _ _)]; exact ramp_le_one _ _ _)).const_mul _
    have hintg : ∫ u, g u ∂ν = f 0 + ∑ j ∈ Finset.range N, Δ j * ∫ u, ramp M j u ∂ν := by
      simp only [hg]
      rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => hint_ramp j),
        integral_finsetSum _ fun j _ => hint_ramp j]
      simp [integral_const_mul]
    rw [hintg]
    refine ((tendsto_const_nhds (x := f 0)).add hsum).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    simp only [hg, cesaro]
    rw [intervalIntegral.integral_add (f := fun _ => f 0)
      (g := fun t => ∑ j ∈ Finset.range N, Δ j * ramp M j (x t)) intervalIntegrable_const
      ((hsumc x hx).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_finsetSum (f := fun j t => Δ j * ramp M j (x t))
      (fun j _ => (continuous_const.mul ((continuous_ramp _ _).comp hx)).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
      sub_zero]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · field_simp
    · exact Finset.sum_congr rfl fun j _ => by ring
  -- pointwise bound `|f - g| ≤ 2 ε + 2 ‖f‖ χ` on `[0, ∞)`
  have hgrid : ∀ k : ℕ, k ≤ N → g ((k : ℝ) / M) = f ((k : ℝ) / M) := by
    intro k hk
    simp only [hg]
    have hr : ∀ j ∈ Finset.range N, Δ j * ramp M j ((k : ℝ) / M) =
        if j < k then Δ j else 0 := by
      intro j _
      unfold ramp
      rw [mul_div_cancel₀ _ hM0.ne']
      split_ifs with hjk
      · have : (1 : ℝ) ≤ k - j := by
          have : j + 1 ≤ k := hjk
          have : ((j + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast this
          push_cast at this; linarith
        rw [max_eq_right (by linarith), min_eq_left this, mul_one]
      · push Not at hjk
        have : (k : ℝ) - j ≤ 0 := by have : (k : ℝ) ≤ j := by exact_mod_cast hjk
                                     linarith
        rw [max_eq_left this, min_eq_right zero_le_one, mul_zero]
    rw [Finset.sum_congr rfl hr, ← Finset.sum_filter, show (Finset.range N).filter (· < k) =
      Finset.range k by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    simp only [hΔ]
    have htel := Finset.sum_range_sub (fun j : ℕ => f ((j : ℝ) / M)) k
    push_cast at htel
    rw [htel]
    simp
  have hbound : ∀ u, 0 ≤ u → |f u - g u| ≤ 2 * ε + 2 * Mf * χ u := by
    intro u hu
    by_cases huR : u ≤ R
    · -- the cell containing `u`
      set k : ℕ := min ⌊(M : ℝ) * u⌋₊ (N - 1) with hk
      have hN1 : 1 ≤ N := by
        simp only [hN]
        exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by
          have : (0 : ℝ) < M := hM0
          exact_mod_cast this.ne'))
      have hkN : k + 1 ≤ N := by simp only [hk]; omega
      have hk_le : (k : ℝ) / M ≤ u := by
        rw [div_le_iff₀ hM0]
        have : (k : ℝ) ≤ ⌊(M : ℝ) * u⌋₊ := by exact_mod_cast min_le_left _ _
        have := Nat.floor_le (by positivity : 0 ≤ (M : ℝ) * u)
        linarith
      have hk_ge : u ≤ ((k : ℝ) + 1) / M := by
        rw [le_div_iff₀ hM0]
        rcases le_total ⌊(M : ℝ) * u⌋₊ (N - 1) with h1 | h1
        · have : k = ⌊(M : ℝ) * u⌋₊ := by simp only [hk]; exact min_eq_left h1
          rw [this]
          have := Nat.lt_floor_add_one ((M : ℝ) * u)
          linarith
        · have : k = N - 1 := by simp only [hk]; exact min_eq_right h1
          have hkR : (k : ℝ) + 1 = N := by
            rw [this]; have : ((N - 1 : ℕ) : ℝ) = N - 1 := by
              rw [Nat.cast_sub hN1]; simp
            rw [this]; ring
          rw [hkR]
          simp only [hN]; push_cast
          nlinarith
      -- `g u = f (k/M) + Δ k * ramp`
      have hsplit : g u = g ((k : ℝ) / M) + Δ k * ramp M k u := by
        simp only [hg]
        rw [add_assoc]
        congr 1
        rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single k]
        · unfold ramp
          rw [mul_div_cancel₀ _ hM0.ne', sub_self, max_self, min_eq_right zero_le_one, mul_zero,
            sub_zero]
        · intro j _ hjk
          rw [← mul_sub]
          unfold ramp
          rw [mul_div_cancel₀ _ hM0.ne']
          rcases lt_or_gt_of_ne hjk with hj | hj
          · have h1 : ((j + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hj
            push_cast at h1
            have hMu : (k : ℝ) ≤ M * u := by rw [div_le_iff₀ hM0] at hk_le; linarith
            rw [max_eq_right (by linarith), max_eq_right (by linarith),
              min_eq_left (by linarith), min_eq_left (by linarith), sub_self, mul_zero]
          · have h1 : ((k + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hj
            push_cast at h1
            have hMu : M * u ≤ (k : ℝ) + 1 := by rw [le_div_iff₀ hM0] at hk_ge; linarith
            rw [max_eq_left (by linarith), max_eq_left (by linarith), sub_self, mul_zero]
        · intro hk'; exact absurd (Finset.mem_range.2 (by omega)) hk'
      rw [hsplit, hgrid k (by omega)]
      have hmem1 : (k : ℝ) / M ∈ Icc (0 : ℝ) R := ⟨by positivity, by linarith⟩
      have hmem2 : ((k : ℝ) + 1) / M ∈ Icc (0 : ℝ) R := ⟨by positivity, by
        have h1 : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hkN
        push_cast at h1
        rw [div_le_iff₀ hM0]; simp only [hN] at h1; push_cast at h1; linarith⟩
      have hmemu : u ∈ Icc (0 : ℝ) R := ⟨hu, huR⟩
      have hd1 : dist u ((k : ℝ) / M) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        have : u - (k : ℝ) / M ≤ 1 / M := by
          have : ((k : ℝ) + 1) / M = (k : ℝ) / M + 1 / M := by ring
          linarith
        linarith
      have hd2 : dist (((k : ℝ) + 1) / M) ((k : ℝ) / M) < δ := by
        rw [Real.dist_eq, show ((k : ℝ) + 1) / M - (k : ℝ) / M = 1 / M by ring,
          abs_of_pos (by positivity)]
        exact hMδ
      have e1 := hδ u hmemu _ hmem1 hd1
      have e2 := hδ _ hmem2 _ hmem1 hd2
      rw [Real.dist_eq] at e1 e2
      have hr0 := ramp_nonneg M k u
      have hr1 := ramp_le_one M k u
      have : |Δ k * ramp M k u| ≤ ε := by
        rw [abs_mul, abs_of_nonneg hr0]
        calc |Δ k| * ramp M k u ≤ ε * 1 := by
              apply mul_le_mul e2.le hr1 hr0 hε0.le
          _ = ε := mul_one ε
      have hχnn := hχ0 u
      calc |f u - (f ((k : ℝ) / M) + Δ k * ramp M k u)|
          ≤ |f u - f ((k : ℝ) / M)| + |Δ k * ramp M k u| := by
            rw [show f u - (f ((k : ℝ) / M) + Δ k * ramp M k u) =
              (f u - f ((k : ℝ) / M)) - Δ k * ramp M k u by ring]
            exact abs_sub _ _
        _ ≤ 2 * ε + 2 * Mf * χ u := by nlinarith
    · push Not at huR
      rw [hχR u huR.le, mul_one]
      have hgR : g u = f R := by
        simp only [hg]
        have hr : ∀ j ∈ Finset.range N, Δ j * ramp M j u = Δ j := by
          intro j hj
          have hj' : j + 1 ≤ N := Finset.mem_range.1 hj
          have h1 : ((j + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hj'
          push_cast at h1
          simp only [hN] at h1; push_cast at h1
          unfold ramp
          have : 1 ≤ (M : ℝ) * u - j := by nlinarith
          rw [max_eq_right (by linarith), min_eq_left this, mul_one]
        rw [Finset.sum_congr rfl hr]
        simp only [hΔ]
        have htel := Finset.sum_range_sub (fun j : ℕ => f ((j : ℝ) / M)) N
        push_cast at htel
        rw [htel]
        simp only [hN]
        push_cast
        rw [mul_div_cancel_right₀ _ hM0.ne']
        simp
      rw [hgR]
      have := f.dist_le_two_norm u R
      rw [Real.dist_eq] at this
      linarith
  -- conclusion
  have hχconv : Tendsto (cesaro (fun t => χ (x t))) atTop (𝓝 (∫ u, χ u ∂ν)) := by
    have h1 := hstep2 (R : ℚ) (by positivity)
    have h0 := hstep2 ((R : ℚ) - 1) (by
      have : (1 : ℚ) ≤ R := by exact_mod_cast hR1
      linarith)
    push_cast at h1 h0
    rw [show (∫ u, χ u ∂ν) = (∫ u, min u (R : ℝ) ∂ν) - ∫ u, min u ((R : ℝ) - 1) ∂ν by
      rw [← integral_sub (hint_min _) (hint_min _)]]
    refine (h1.sub h0).congr fun T => ?_
    rw [← cesaro_sub (hx.min continuous_const) (hx.min continuous_const)]
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 ((hgconv.sub tendsto_const_nhds).abs.eventually
    (gt_mem_nhds (show |(∫ u, g u ∂ν) - ∫ u, g u ∂ν| < ε by simp [hε0])))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (hχconv.eventually (gt_mem_nhds
    (show ∫ u, χ u ∂ν < 2 * ε by linarith)))
  refine ⟨max (max T₁ T₂) 1, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith [le_max_right (max T₁ T₂) 1]
  have h1 := hT₁ T (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT)
  have h2 := hT₂ T (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT)
  have hfx : Continuous (fun t => f (x t)) := f.continuous.comp hx
  have hgx : Continuous (fun t => g (x t)) := hgc.comp hx
  have hχx : Continuous (fun t => χ (x t)) := hχc.comp hx
  -- `|cesaro (f ∘ x) - cesaro (g ∘ x)| ≤ 2 ε + 2 ‖f‖ cesaro (χ ∘ x)`
  have hA : |cesaro (fun t => f (x t)) T - cesaro (fun t => g (x t)) T| ≤
      2 * ε + 2 * Mf * cesaro (fun t => χ (x t)) T := by
    rw [← cesaro_sub hfx hgx]
    have : |cesaro (fun t => f (x t) - g (x t)) T| ≤
        cesaro (fun t => 2 * ε + 2 * Mf * χ (x t)) T := by
      simp only [cesaro]
      rw [abs_mul, abs_of_pos (inv_pos.2 hT0)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hT0).le
      refine (intervalIntegral.abs_integral_le_integral_abs hT0.le).trans ?_
      exact intervalIntegral.integral_mono_on hT0.le ((hfx.sub hgx).abs.intervalIntegrable _ _)
        ((continuous_const.add (continuous_const.mul hχx)).intervalIntegrable _ _)
        fun t _ => hbound (x t) (hx0 t)
    have e : cesaro (fun t => 2 * ε + 2 * Mf * χ (x t)) T =
        2 * ε + 2 * Mf * cesaro (fun t => χ (x t)) T := by
      simp only [cesaro]
      rw [intervalIntegral.integral_add (f := fun _ => 2 * ε) (g := fun t => 2 * Mf * χ (x t))
        intervalIntegrable_const ((continuous_const.mul hχx).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul (2 * Mf) (fun t => χ (x t))]
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      field_simp
    rw [e] at this
    exact this
  -- `|∫ f - ∫ g| ≤ 2 ε + 2 ‖f‖ ∫ χ`
  have hB : |(∫ u, f u ∂ν) - ∫ u, g u ∂ν| ≤ 2 * ε + 2 * Mf * ∫ u, χ u ∂ν := by
    have hgi : Integrable g ν := by
      have hint_ramp : ∀ j : ℕ, Integrable (fun u => Δ j * ramp M j u) ν := fun j =>
        ((integrable_const 1).mono' (continuous_ramp _ _).aestronglyMeasurable
          (Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_of_nonneg (ramp_nonneg _ _ _)]
            exact ramp_le_one _ _ _)).const_mul _
      have h1 : Integrable (fun u => ∑ j ∈ Finset.range N, Δ j * ramp M j u) ν :=
        integrable_finsetSum (Finset.range N) fun j _ => hint_ramp j
      have h2 := (integrable_const (μ := ν) (f 0)).add h1
      exact h2.congr (Eventually.of_forall fun u => rfl)
    have hχi : Integrable χ ν := (hint_min _).sub (hint_min _)
    rw [← integral_sub (f.integrable ν) hgi]
    calc |∫ u, (f u - g u) ∂ν| ≤ ∫ u, |f u - g u| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ u, (2 * ε + 2 * Mf * χ u) ∂ν := by
          apply integral_mono_ae ((f.integrable ν).sub hgi).abs
            ((integrable_const _).add (hχi.const_mul _))
          filter_upwards [hν0] with u hu using hbound u hu
      _ = 2 * ε + 2 * Mf * ∫ u, χ u ∂ν := by
          rw [integral_add (integrable_const _) (hχi.const_mul _),
            integral_const_mul (2 * Mf) (fun u => χ u)]
          simp
  have hχpos : 0 ≤ cesaro (fun t => χ (x t)) T := by
    simp only [cesaro]
    exact mul_nonneg (inv_pos.2 hT0).le (intervalIntegral.integral_nonneg hT0.le fun t _ =>
      hχ0 _)
  rw [Real.dist_eq]
  have hεη : 5 * ε + 6 * Mf * ε < η := by
    have : ε * (8 * (Mf + 1)) = η := by rw [hε]; field_simp
    nlinarith
  calc |cesaro (fun t => f (x t)) T - ∫ u, f u ∂ν|
      ≤ |cesaro (fun t => f (x t)) T - cesaro (fun t => g (x t)) T| +
        |cesaro (fun t => g (x t)) T - ∫ u, g u ∂ν| + |(∫ u, g u ∂ν) - ∫ u, f u ∂ν| := by
        have := abs_sub_le (cesaro (fun t => f (x t)) T) (cesaro (fun t => g (x t)) T)
          (∫ u, f u ∂ν)
        have := abs_sub_le (cesaro (fun t => g (x t)) T) (∫ u, g u ∂ν) (∫ u, f u ∂ν)
        linarith
    _ ≤ (2 * ε + 2 * Mf * (2 * ε)) + ε + (2 * ε + 2 * Mf * ε) := by
        have h2' := h2.le
        have e1 : |cesaro (fun t => f (x t)) T - cesaro (fun t => g (x t)) T| ≤
            2 * ε + 2 * Mf * (2 * ε) := hA.trans (by gcongr)
        have e2 : |cesaro (fun t => g (x t)) T - ∫ u, g u ∂ν| ≤ ε := h1.le
        have e3 : |(∫ u, g u ∂ν) - ∫ u, f u ∂ν| ≤ 2 * ε + 2 * Mf * ε := by
          rw [abs_sub_comm]
          exact hB.trans (by gcongr)
        linarith
    _ < η := by linarith

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/-!
# The model's noise path, exponential moments, and integrability of window functionals
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
open WantedExt.Biology.StochasticFoodChainWanted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma covariance_congr_ae {X X' Y Y' : Ω → ℝ} (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') :
    cov[X, Y; P] = cov[X', Y'; P] := by
  unfold ProbabilityTheory.covariance
  rw [integral_congr_ae hX, integral_congr_ae hY]
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω h1 h2
  rw [h1, h2]

variable {a : Coefficients 2} {Γ : Matrix (Fin 2) (Fin 2) ℝ} {B : Fin 2 → ℝ≥0 → Ω → ℝ}
  {X : ℝ≥0 → State 2 → Ω → State 2}

/- The real-time continuous noise path. -/
noncomputable def noiseR (P : Measure Ω) (a : Coefficients 2) (Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → State 2 → Ω → State 2) (ω : Ω) : C(ℝ, ℝ) :=
  (noisePath P a Γ B X ω).comp ⟨Real.toNNReal, continuous_real_toNNReal⟩

@[simp] lemma noiseR_apply (ω : Ω) (t : ℝ) :
    noiseR P a Γ B X ω t = noisePath P a Γ B X ω t.toNNReal := rfl

variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma ae_noiseR_eq (hX : IsFoodChain P a Γ B X) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, noiseR P a Γ B X ω t = preyNoise Γ B t.toNNReal ω := by
  filter_upwards [ae_noisePath_eq hX] with ω hω t
  exact hω _

theorem isNoisePath_noiseR (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P) (hX : IsFoodChain P a Γ B X) :
    IsNoisePath P (noiseR P a Γ B X) (sig0 Γ) := by
  have hae : ∀ t : ℝ, (fun ω => preyNoise Γ B t.toNNReal ω) =ᵐ[P]
      (fun ω => noiseR P a Γ B X ω t) := fun t => by
    filter_upwards [ae_noiseR_eq hX] with ω hω using (hω t).symm
  refine ⟨?_, ?_, ?_, ?_, sig0_nonneg Γ⟩
  · rw [ContinuousMap.measurable_iff_eval]
    intro t
    change Measurable (fun ω => noisePath P a Γ B X ω t.toNNReal)
    exact (ContinuousMap.measurable_eval _).comp (measurable_noisePath hX)
  · exact ((preyNoise_isGaussianProcess hB hBindep).comp_right Real.toNNReal).congr hae
  · intro t
    rw [← integral_congr_ae (hae t), preyNoise_integral hB]
  · intro s t
    rw [← covariance_congr_ae (hae s) (hae t), preyNoise_covariance hB hBindep]
    simp [Real.coe_toNNReal']

namespace IsNoisePath

variable {W : Ω → C(ℝ, ℝ)} {σ : ℝ}

omit [IsProbabilityMeasure P] in
lemma hasLaw_eval (hW : IsNoisePath P W σ) {v : ℝ} (hv : 0 ≤ v) :
    HasLaw (fun ω => W ω v) (gaussianReal 0 ⟨σ * v, mul_nonneg hW.nonneg hv⟩) P := by
  have h := (hW.gauss.hasGaussianLaw_eval v).map_eq_gaussianReal
  have hmean : P[fun ω => W ω v] = 0 := hW.mean v
  have hvar : Var[fun ω => W ω v; P] = σ * v := by
    rw [← covariance_self (hW.aemeasurable_eval v), hW.cov_nonneg hv hv, min_self]
  refine ⟨hW.aemeasurable_eval v, ?_⟩
  rw [h, hmean, hvar, Real.toNNReal_of_nonneg (mul_nonneg hW.nonneg hv)]
  rfl

omit [IsProbabilityMeasure P] in
lemma integrable_exp (hW : IsNoisePath P W σ) {v : ℝ} (hv : 0 ≤ v) (b : ℝ) :
    Integrable (fun ω => Real.exp (b * W ω v)) P := by
  have h := hW.hasLaw_eval hv
  have := integrable_exp_mul_gaussianReal (μ := 0) (v := ⟨σ * v, mul_nonneg hW.nonneg hv⟩) b
  rw [← h.map_eq] at this
  exact (integrable_map_measure (by fun_prop) h.aemeasurable).1 this

omit [IsProbabilityMeasure P] in
lemma integral_exp (hW : IsNoisePath P W σ) {v : ℝ} (hv : 0 ≤ v) (b : ℝ) :
    ∫ ω, Real.exp (b * W ω v) ∂P = Real.exp (σ * v * b ^ 2 / 2) := by
  have := mgf_gaussianReal (hW.hasLaw_eval hv) b
  simp only [mgf] at this
  rw [this]
  congr 1
  change 0 * b + σ * v * b ^ 2 / 2 = σ * v * b ^ 2 / 2
  ring

end IsNoisePath

/-! ### The window functional -/

/- `∫₀^L e^{-(c v + ρ v)} dv`. -/
noncomputable def Fint (c L : ℝ) (ρ : C(ℝ, ℝ)) : ℝ := ∫ v in (0 : ℝ)..L, Real.exp (-(c * v + ρ v))

lemma continuous_Fint (c L : ℝ) : Continuous (Fint c L) := by
  have h : Continuous (Function.uncurry fun (ρ : C(ℝ, ℝ)) (v : ℝ) =>
      Real.exp (-(c * v + ρ v))) := by fun_prop
  have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
    (a₀ := 0) (s := fun _ => L) h continuous_const
  exact this

lemma continuous_exp_path (c : ℝ) (ρ : C(ℝ, ℝ)) :
    Continuous (fun v => Real.exp (-(c * v + ρ v))) := by
  have := ρ.continuous
  fun_prop

lemma Fint_pos (c : ℝ) {L : ℝ} (hL : 0 < L) (ρ : C(ℝ, ℝ)) : 0 < Fint c L ρ :=
  intervalIntegral.intervalIntegral_pos_of_pos_on ((continuous_exp_path c ρ).intervalIntegrable _ _)
    (fun _ _ => Real.exp_pos _) hL

/- **Cauchy–Schwarz bound** `(∫₀^L e^{-g})⁻¹ ≤ L⁻² ∫₀^L e^{g}`. -/
lemma inv_Fint_le (c : ℝ) {L : ℝ} (hL : 0 < L) (ρ : C(ℝ, ℝ)) :
    (Fint c L ρ)⁻¹ ≤ (L ^ 2)⁻¹ * ∫ v in (0 : ℝ)..L, Real.exp (c * v + ρ v) := by
  set A := Fint c L ρ
  set Bv := ∫ v in (0 : ℝ)..L, Real.exp (c * v + ρ v)
  have hA : 0 < A := Fint_pos c hL ρ
  have hcont2 : Continuous (fun v => Real.exp (c * v + ρ v)) :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_id).add ρ.continuous)
  set lam := L / A
  have hlam : 0 < lam := div_pos hL hA
  -- pointwise `2 ≤ lam e^{-g} + lam⁻¹ e^{g}`
  have hpt : ∀ v, 2 ≤ lam * Real.exp (-(c * v + ρ v)) + lam⁻¹ * Real.exp (c * v + ρ v) := by
    intro v
    set y := lam * Real.exp (-(c * v + ρ v))
    have hy : 0 < y := mul_pos hlam (Real.exp_pos _)
    have : lam⁻¹ * Real.exp (c * v + ρ v) = y⁻¹ := by
      simp only [y, mul_inv, Real.exp_neg, inv_inv]
    rw [this]
    have : (y - 1) ^ 2 / y ≥ 0 := div_nonneg (sq_nonneg _) hy.le
    have h2 : (y - 1) ^ 2 / y = y + y⁻¹ - 2 := by field_simp; ring
    linarith
  have hint := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => (2 : ℝ))
    (g := fun v => lam * Real.exp (-(c * v + ρ v)) + lam⁻¹ * Real.exp (c * v + ρ v)) hL.le
    intervalIntegrable_const
    (((continuous_const.mul (continuous_exp_path c ρ)).add
        (continuous_const.mul hcont2)).intervalIntegrable 0 L)
    fun v _ => hpt v
  rw [intervalIntegral.integral_add (f := fun v => lam * Real.exp (-(c * v + ρ v)))
    (g := fun v => lam⁻¹ * Real.exp (c * v + ρ v))
    ((continuous_const.mul (continuous_exp_path c ρ)).intervalIntegrable _ _)
    ((continuous_const.mul hcont2).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hint
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
  change L * 2 ≤ lam * A + lam⁻¹ * Bv at hint
  have hlamA : lam * A = L := by simp only [lam]; field_simp
  rw [hlamA] at hint
  have : L ≤ lam⁻¹ * Bv := by linarith
  have hLB : L ^ 2 ≤ A * Bv := by
    have := mul_le_mul_of_nonneg_left this hL.le
    simp only [lam, inv_div] at this
    field_simp at this
    nlinarith
  rw [inv_le_iff_one_le_mul₀' hA]
  calc 1 = (L ^ 2)⁻¹ * L ^ 2 := by field_simp
    _ ≤ (L ^ 2)⁻¹ * (A * Bv) := by gcongr
    _ = A * ((L ^ 2)⁻¹ * Bv) := by ring

variable {W : Ω → C(ℝ, ℝ)} {σ : ℝ}

omit [IsProbabilityMeasure P] in
lemma measurable_Fint_stop (hW : IsNoisePath P W σ) (c L : ℝ) :
    Measurable (fun ω => Fint c L (stopPiece (W ω) L)) :=
  (continuous_Fint c L).measurable.comp (measurable_stopPiece hW.meas L)

/- **Integrability of window means.** -/
lemma integrable_inv_Fint_stop (hW : IsNoisePath P W σ) (c : ℝ) {L : ℝ} (hL : 0 < L) :
    Integrable (fun ω => (Fint c L (stopPiece (W ω) L))⁻¹) P := by
  -- dominate by `L⁻² ∫₀^L e^{c v + W v} dv`
  set Hf : ℝ × Ω → ℝ := fun p => Real.exp (c * p.1 + W p.2 p.1) with hHf
  have hHm : Measurable Hf :=
    Real.measurable_exp.comp ((measurable_const.mul measurable_fst).add
      (measurable_eval₂ hW.meas))
  set μL := volume.restrict (Set.Ioc (0 : ℝ) L)
  have : IsFiniteMeasure μL := isFiniteMeasure_restrict.2 (by simp)
  have hprod : Integrable Hf (μL.prod P) := by
    rw [integrable_prod_iff hHm.aestronglyMeasurable]
    have hae : ∀ᵐ v ∂μL, v ∈ Set.Ioc (0 : ℝ) L := ae_restrict_mem measurableSet_Ioc
    constructor
    · filter_upwards [hae] with v hv
      have := (hW.integrable_exp hv.1.le 1).const_mul (Real.exp (c * v))
      refine this.congr (Eventually.of_forall fun ω => ?_)
      simp only [hHf, one_mul]
      rw [← Real.exp_add]
    · refine (integrable_const (Real.exp (|c| * L) * Real.exp (σ * L / 2))).mono'
        (hHm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_
      filter_upwards [hae] with v hv
      have hv0 : 0 ≤ v := hv.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have : ∫ ω, ‖Hf (v, ω)‖ ∂P = Real.exp (c * v) * Real.exp (σ * v / 2) := by
        simp only [hHf, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have h1 := hW.integral_exp hv0 1
        simp only [one_mul, one_pow, mul_one] at h1
        rw [← h1, ← integral_const_mul]
        congr 1; funext ω; rw [← Real.exp_add]
      rw [this, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have h1 : c * v ≤ |c| * L := by
        calc c * v ≤ |c| * v := mul_le_mul_of_nonneg_right (le_abs_self c) hv0
          _ ≤ |c| * L := mul_le_mul_of_nonneg_left hv.2 (abs_nonneg c)
      have h2 : σ * v / 2 ≤ σ * L / 2 := by
        have := mul_le_mul_of_nonneg_left hv.2 hW.nonneg; linarith
      linarith
  have hdom : Integrable (fun ω => (L ^ 2)⁻¹ * ∫ v, Hf (v, ω) ∂μL) P :=
    hprod.integral_prod_right.const_mul _
  refine hdom.mono' ((measurable_Fint_stop hW c L).inv.aestronglyMeasurable)
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (Fint_pos c hL _))]
  refine (inv_Fint_le c hL _).trans (le_of_eq ?_)
  congr 1
  rw [intervalIntegral.integral_of_le hL.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
  simp only [hHf, stopPiece_apply, clampTo_of_mem hv.1.le hv.2]

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/-!
# Two Fatou-type lemmas, and the explicit prey path on the face
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
open WantedExt.Biology.StochasticFoodChainWanted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/- **Upper half of a generalized dominated convergence theorem.** -/
lemma gen_dct_upper {V A : ℕ → Ω → ℝ} (hV0 : ∀ n, ∀ᵐ ω ∂P, 0 ≤ V n ω)
    (hVA : ∀ n, ∀ᵐ ω ∂P, V n ω ≤ A n ω)
    (hVm : ∀ n, Measurable (V n)) (hAm : ∀ n, Measurable (A n)) (hAi : ∀ n, Integrable (A n) P)
    {α β : ℝ} (hA : ∀ᵐ ω ∂P, Tendsto (fun n => A n ω) atTop (𝓝 α))
    (hV : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (𝓝 β))
    (hAint : Tendsto (fun n => ∫ ω, A n ω ∂P) atTop (𝓝 α)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∫ ω, V n ω ∂P ≤ β + ε := by
  intro ε hε
  have hVi : ∀ n, Integrable (V n) P := fun n =>
    (hAi n).mono' (hVm n).aestronglyMeasurable (by
      filter_upwards [hV0 n, hVA n] with ω h1 h2
      rw [Real.norm_eq_abs, abs_of_nonneg h1]; exact h2)
  have hle : ∀ n, ∫ ω, V n ω ∂P ≤ ∫ ω, A n ω ∂P := fun n =>
    integral_mono_ae (hVi n) (hAi n) (hVA n)
  by_cases hab : α - β < ε / 2
  · filter_upwards [hAint.eventually (gt_mem_nhds (show α < α + ε / 2 by linarith))] with n hn
    linarith [hle n]
  push Not at hab
  -- Fatou on `A - V`
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  set D : ℕ → Ω → ℝ := fun n ω => A n ω - V n ω
  have hD0 : ∀ n, ∀ᵐ ω ∂P, 0 ≤ D n ω := fun n => by
    filter_upwards [hVA n] with ω h; simp only [D]; linarith
  have hfatou := lintegral_liminf_le (μ := P) (u := atTop)
    (f := fun n ω => ENNReal.ofReal (D n ω)) fun n => ((hAm n).sub (hVm n)).ennreal_ofReal
  have hlhs : ∫⁻ ω, liminf (fun n => ENNReal.ofReal (D n ω)) atTop ∂P = ENNReal.ofReal (α - β) := by
    rw [lintegral_congr_ae (g := fun _ => ENNReal.ofReal (α - β))]
    · simp
    · filter_upwards [hA, hV] with ω h1 h2
      have := ((ENNReal.continuous_ofReal.tendsto _).comp (h1.sub h2))
      exact this.liminf_eq
  have hint_eq : ∀ n, ∫⁻ ω, ENNReal.ofReal (D n ω) ∂P =
      ENNReal.ofReal (∫ ω, A n ω ∂P - ∫ ω, V n ω ∂P) := by
    intro n
    rw [← integral_sub (hAi n) (hVi n)]
    have := ofReal_integral_eq_lintegral_ofReal (μ := P) (f := fun ω => A n ω - V n ω)
      ((hAi n).sub (hVi n)) (hD0 n)
    rw [this]
  simp_rw [hint_eq] at hfatou
  rw [hlhs] at hfatou
  -- frequently the integral of `A - V` is small
  have hfreq : ∃ᶠ n in atTop, ∫ ω, A n ω ∂P - ∫ ω, V n ω ∂P ≤ α - β - ε / 2 := by
    have hAev := hAint.eventually (gt_mem_nhds (show α < α + ε / 2 by linarith))
    refine (hcon.and_eventually hAev).mono fun n hn => ?_
    push Not at hn
    linarith [hn.1, hn.2]
  have hlim : liminf (fun n => ENNReal.ofReal (∫ ω, A n ω ∂P - ∫ ω, V n ω ∂P)) atTop ≤
      ENNReal.ofReal (α - β - ε / 2) :=
    Filter.liminf_le_of_frequently_le' (hfreq.mono fun n hn => ENNReal.ofReal_le_ofReal hn)
  have := hfatou.trans hlim
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at this
  linarith

omit [IsProbabilityMeasure P] in
/- **A Fatou bound.** -/
lemma fatou_bound {Q : ℕ → Ω → ℝ} {G : Ω → ℝ} (hQ0 : ∀ n ω, 0 ≤ Q n ω)
    (hQm : ∀ n, Measurable (Q n)) (hQi : ∀ n, Integrable (Q n) P) (hGm : Measurable G)
    (hG0 : ∀ ω, 0 ≤ G ω) (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Q n ω) atTop (𝓝 (G ω))) {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∫ ω, Q n ω ∂P ≤ C) :
    Integrable G P ∧ ∫ ω, G ω ∂P ≤ C := by
  have hfatou := lintegral_liminf_le (μ := P) (u := atTop)
    (f := fun n ω => ENNReal.ofReal (Q n ω)) fun n => (hQm n).ennreal_ofReal
  have hlhs : ∫⁻ ω, liminf (fun n => ENNReal.ofReal (Q n ω)) atTop ∂P =
      ∫⁻ ω, ENNReal.ofReal (G ω) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hlim] with ω h
    exact ((ENNReal.continuous_ofReal.tendsto _).comp h).liminf_eq
  have hint_eq : ∀ n, ∫⁻ ω, ENNReal.ofReal (Q n ω) ∂P = ENNReal.ofReal (∫ ω, Q n ω ∂P) := fun n =>
    (ofReal_integral_eq_lintegral_ofReal (hQi n) (Eventually.of_forall fun ω => hQ0 n ω)).symm
  simp_rw [hint_eq] at hfatou
  rw [hlhs] at hfatou
  have hlim' : liminf (fun n => ENNReal.ofReal (∫ ω, Q n ω ∂P)) atTop ≤ ENNReal.ofReal C :=
    Filter.liminf_le_of_le (by isBoundedDefault) fun b hb => by
      obtain ⟨n, hn1, hn2⟩ := (hb.and hC).exists
      exact hn1.trans (ENNReal.ofReal_le_ofReal hn2)
  have hfin := hfatou.trans hlim'
  have hGi : Integrable G P := by
    refine ⟨hGm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hG0)]
    exact lt_of_le_of_lt hfin ENNReal.ofReal_lt_top
  refine ⟨hGi, ?_⟩
  have hC0 : 0 ≤ C := by
    obtain ⟨n, hn⟩ := hC.exists
    have := integral_nonneg (μ := P) (f := fun ω => Q n ω) (fun ω => hQ0 n ω)
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hGi (Eventually.of_forall hG0)] at hfin
  rwa [ENNReal.ofReal_le_ofReal_iff hC0] at hfin

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/-!
# The explicit prey path on the face: inverse formula, window domination, pathwise mean
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
open WantedExt.Biology.StochasticFoodChainWanted

variable {a : Coefficients 2} {Γ : Matrix (Fin 2) (Fin 2) ℝ}

lemma Fint_revPiece_self (c : ℝ) (w : C(ℝ, ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    Fint c t (revPiece w t t) =
      (∫ u in (0 : ℝ)..t, Real.exp (c * u + w u)) * Real.exp (-(c * t + w t)) := by
  unfold Fint
  have h1 : ∫ v in (0 : ℝ)..t, Real.exp (-(c * v + revPiece w t t v)) =
      ∫ v in (0 : ℝ)..t, Real.exp (c * (t - v) + w (t - v)) * Real.exp (-(c * t + w t)) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le ht] at hv
    simp only [revPiece_apply, clampTo_of_mem hv.1 hv.2]
    rw [← Real.exp_add]
    congr 1
    ring
  have hsub : ∫ v in (0 : ℝ)..t, Real.exp (c * (t - v) + w (t - v)) =
      ∫ u in (0 : ℝ)..t, Real.exp (c * u + w u) := by
    have := intervalIntegral.integral_comp_sub_left (fun u => Real.exp (c * u + w u)) t
      (a := 0) (b := t)
    simp only [sub_self, sub_zero] at this
    exact this
  rw [h1, intervalIntegral.integral_mul_const, hsub]

lemma Fint_mono_window (c : ℝ) (w : C(ℝ, ℝ)) {L t : ℝ} (hL : 0 ≤ L) (hLt : L ≤ t) :
    Fint c L (revPiece w t L) ≤ Fint c t (revPiece w t t) := by
  unfold Fint
  have heq : ∫ v in (0 : ℝ)..L, Real.exp (-(c * v + revPiece w t L v)) =
      ∫ v in (0 : ℝ)..L, Real.exp (-(c * v + revPiece w t t v)) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hL] at hv
    simp only [revPiece_apply, clampTo_of_mem hv.1 hv.2, clampTo_of_mem hv.1 (le_trans hv.2 hLt)]
  rw [heq]
  have hc := continuous_exp_path c (revPiece w t t)
  have := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) 0 L)
    (hc.intervalIntegrable L t)
  have h0 : 0 ≤ ∫ v in L..t, Real.exp (-(c * v + revPiece w t t v)) :=
    intervalIntegral.integral_nonneg hLt fun _ _ => (Real.exp_pos _).le
  linarith

namespace GoodPath

variable {y : State 2} {e : Fin 2 → ℝ≥0 → ℝ} {z : ℝ≥0 → State 2} {w : C(ℝ, ℝ)}

/- **Inverse formula on the face.** -/
lemma face_inv (hz : GoodPath a Γ y e z) (hy0 : 0 < y 0) (hy1 : y 1 = 0)
    (hw : ∀ u, 0 ≤ u → e 0 u.toNNReal = w u) {t : ℝ} (ht : 0 ≤ t) :
    (rpath z t 0)⁻¹ = Real.exp (-(preyGrowth a Γ * t + w t)) / y 0 +
      a.selfLimitation * Fint (preyGrowth a Γ) t (revPiece w t t) := by
  set c := preyGrowth a Γ
  set s := a.selfLimitation
  set p : ℝ → ℝ := fun u => rpath z u 0 with hp_def
  have hpc : Continuous p := continuous_rpath_apply hz.cont 0
  have hzq : ∀ u, rpath z u 1 = 0 := fun u => hz.zero _ 1 hy1
  have hJ : ∀ u, ∫ v in (0 : ℝ)..u, rpath z v 1 = 0 := fun u => by simp [hzq]
  have hpe : ∀ u, 0 ≤ u → p u * Real.exp (s * ∫ v in (0 : ℝ)..u, p v) =
      y 0 * Real.exp (c * u + w u) := by
    intro u hu
    have := hz.prey_mul_exp hy0 hu
    rw [hJ, mul_zero, sub_zero, hw u hu] at this
    exact this
  have hexpI : Real.exp (s * ∫ v in (0 : ℝ)..t, p v) =
      1 + s * y 0 * ∫ u in (0 : ℝ)..t, Real.exp (c * u + w u) := by
    rw [exp_integral_eq hpc]
    congr 1
    have : ∫ u in (0 : ℝ)..t, s * p u * Real.exp (s * ∫ v in (0 : ℝ)..u, p v) =
        ∫ u in (0 : ℝ)..t, s * y 0 * Real.exp (c * u + w u) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le ht] at hu
      rw [mul_assoc, hpe u hu.1]
      ring
    rw [this, intervalIntegral.integral_const_mul]
  rw [Fint_revPiece_self c w ht]
  have hp := hpe t ht
  have hpt : 0 < p t := hz.rpath_pos hy0 t
  change (p t)⁻¹ = _
  set E := Real.exp (s * ∫ v in (0 : ℝ)..t, p v)
  set K := ∫ u in (0 : ℝ)..t, Real.exp (c * u + w u)
  have hinv : (p t)⁻¹ = E * Real.exp (-(c * t + w t)) / y 0 := by
    rw [Real.exp_neg]
    have hE1 : Real.exp (c * t + w t) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
    linarith [hp]
  rw [hinv, hexpI]
  field_simp

/- **Window domination on the face.** -/
lemma face_le_window (hz : GoodPath a Γ y e z) (ha : a.Positive) (hy0 : 0 < y 0) (hy1 : y 1 = 0)
    (hw : ∀ u, 0 ≤ u → e 0 u.toNNReal = w u) {L t : ℝ} (hL : 0 < L) (hLt : L ≤ t) :
    rpath z t 0 ≤ (a.selfLimitation * Fint (preyGrowth a Γ) L (revPiece w t L))⁻¹ := by
  have hs : 0 < a.selfLimitation := ha.1
  have hpt : 0 < rpath z t 0 := hz.rpath_pos hy0 t
  have hF : 0 < Fint (preyGrowth a Γ) L (revPiece w t L) := Fint_pos _ hL _
  rw [← inv_inv (rpath z t 0)]
  apply inv_anti₀ (by positivity)
  rw [hz.face_inv hy0 hy1 hw (by linarith)]
  have := Fint_mono_window (preyGrowth a Γ) w hL.le hLt
  have h2 : 0 ≤ Real.exp (-(preyGrowth a Γ * t + w t)) / y 0 := by positivity
  nlinarith

/- **Pathwise mean on the face.** -/
lemma face_cesaro (hz : GoodPath a Γ y e z) (ha : a.Positive) (hy0 : 0 < y 0) (hy1 : y 1 = 0)
    (hw : ∀ u, 0 ≤ u → e 0 u.toNNReal = w u) (hc : 0 < preyGrowth a Γ)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, ∀ u : ℝ, 0 ≤ u → u ≤ t →
      |e 0 u.toNNReal| ≤ ε * t) :
    Tendsto (cesaro (fun u => rpath z u 0)) atTop
      (𝓝 (preyGrowth a Γ / a.selfLimitation)) := by
  set c := preyGrowth a Γ
  set s := a.selfLimitation
  have hs : 0 < s := ha.1
  have hupper := hz.prey_integral_le ha hy0 hy1.ge he hc.le le_rfl
  -- lower bound
  have hlower : ∀ ε > 0, ∀ᶠ t in atTop, (c / s - ε) * t ≤ ∫ u in (0 : ℝ)..t, rpath z u 0 := by
    intro ε hε
    set ε' := s * ε / 6 with hε'
    have hε'0 : 0 < ε' := by positivity
    set K := c - Real.log s - Real.log (y 0)
    filter_upwards [he ε' hε'0, eventually_ge_atTop 1, eventually_ge_atTop (K / ε')]
      with t ht ht1 htK
    have ht0 : 0 ≤ t := by linarith
    -- `p t ≤ exp (c + 2 ε' t) / s`
    have hwin := hz.face_le_window ha hy0 hy1 hw one_pos ht1
    have hF : Real.exp (-(c + 2 * ε' * t)) ≤ Fint c 1 (revPiece w t 1) := by
      unfold Fint
      have := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => Real.exp
          (-(c + 2 * ε' * t)))
        (g := fun v => Real.exp (-(c * v + revPiece w t 1 v))) zero_le_one intervalIntegrable_const
        ((continuous_exp_path c _).intervalIntegrable _ _) (fun v hv => by
          apply Real.exp_le_exp.2
          simp only [revPiece_apply, clampTo_of_mem hv.1 hv.2]
          have h1 := ht t ht0 le_rfl
          have h2 := ht (t - v) (by linarith [hv.2]) (by linarith [hv.1])
          rw [← hw t ht0, ← hw (t - v) (by linarith [hv.2])]
          have h3 : c * v ≤ c := by nlinarith [hv.2]
          have := le_abs_self (e 0 t.toNNReal)
          have := neg_abs_le (e 0 (t - v).toNNReal)
          linarith)
      simpa using this
    have hp_le : rpath z t 0 ≤ Real.exp (c + 2 * ε' * t) / s := by
      refine hwin.trans ?_
      have h1 : (s * Fint c 1 (revPiece w t 1))⁻¹ ≤ (s * Real.exp (-(c + 2 * ε' * t)))⁻¹ :=
        inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hF hs.le)
      refine h1.trans (le_of_eq ?_)
      rw [Real.exp_neg]
      field_simp
    -- the log identity
    have hpos := hz.rpath_pos hy0 t
    have hid := hz.prey_mul_exp hy0 ht0
    have hzq : ∀ u, rpath z u 1 = 0 := fun u => hz.zero _ 1 hy1
    simp only [hzq, intervalIntegral.integral_zero, mul_zero, sub_zero] at hid
    have hlog : Real.log (rpath z t 0) + s * ∫ u in (0 : ℝ)..t, rpath z u 0 =
        Real.log (y 0) + c * t + e 0 t.toNNReal := by
      have := congrArg Real.log hid
      rwa [Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_mul hy0.ne' (Real.exp_pos _).ne', Real.log_exp, ← add_assoc] at this
    have hlogp : Real.log (rpath z t 0) ≤ c + 2 * ε' * t - Real.log s := by
      have := Real.log_le_log hpos hp_le
      rwa [Real.log_div (Real.exp_pos _).ne' hs.ne', Real.log_exp] at this
    have he0 : -(ε' * t) ≤ e 0 t.toNNReal := by
      have := ht t ht0 le_rfl
      linarith [neg_abs_le (e 0 t.toNNReal)]
    have hKt : K ≤ ε' * t := by
      have := (div_le_iff₀ hε'0).1 htK; linarith
    have : s * ((c / s - ε) * t) ≤ s * ∫ u in (0 : ℝ)..t, rpath z u 0 := by
      have e1 : s * ((c / s - ε) * t) = c * t - 6 * ε' * t := by
        rw [hε']; field_simp
      rw [e1]
      simp only [K] at hKt
      nlinarith
    exact le_of_mul_le_mul_left this hs
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hupper (ε / 2) (by linarith))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (hlower (ε / 2) (by linarith))
  refine ⟨max (max T₁ T₂) 1, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith [le_max_right (max T₁ T₂) 1]
  have h1 := hT₁ t (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht)
  have h2 := hT₂ t (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht)
  rw [Real.dist_eq, cesaro, abs_lt]
  constructor
  · have : (c / s - ε / 2) ≤ t⁻¹ * ∫ u in (0 : ℝ)..t, rpath z u 0 := by
      rw [le_inv_mul_iff₀ ht0]; linarith
    linarith
  · have : t⁻¹ * ∫ u in (0 : ℝ)..t, rpath z u 0 ≤ (c / s + ε / 2) := by
      rw [inv_mul_le_iff₀ ht0]; linarith
    linarith

end GoodPath

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/-!
# The candidate stationary prey variable `G = (s ∫₀^∞ e^{-(c v + W v)} dv)⁻¹`
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
open WantedExt.Biology.StochasticFoodChainWanted

/- Sublinear growth of a path on `[0, ∞)`. -/
def SubLinear (w : C(ℝ, ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, ∀ u : ℝ, 0 ≤ u → u ≤ t → |w u| ≤ ε * t

/- `∫₀^∞ e^{-(c v + w v)} dv`. -/
noncomputable def Finf (c : ℝ) (w : C(ℝ, ℝ)) : ℝ :=
  ∫ v in Ioi (0 : ℝ), Real.exp (-(c * v + w v))

lemma Fint_stop_eq (c : ℝ) (w : C(ℝ, ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    Fint c t (stopPiece w t) = ∫ v in (0 : ℝ)..t, Real.exp (-(c * v + w v)) := by
  unfold Fint
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le ht] at hv
  simp only [stopPiece_apply, clampTo_of_mem hv.1 hv.2]

lemma integrableOn_exp_path {c : ℝ} (hc : 0 < c) {w : C(ℝ, ℝ)} (hw : SubLinear w) :
    IntegrableOn (fun v => Real.exp (-(c * v + w v))) (Ioi 0) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hw (c / 2) (by linarith))
  set T' := max T 0
  have hT'0 : 0 ≤ T' := le_max_right _ _
  have hcont := continuous_exp_path c w
  have h1 : IntegrableOn (fun v => Real.exp (-(c * v + w v))) (Ioc 0 T') :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun v => Real.exp (-(c * v + w v))) (Ioi T') := by
    refine (exp_neg_integrableOn_Ioi T' (b := c / 2) (by linarith)).mono'
      hcont.aestronglyMeasurable.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_)
    have hv' : T' < v := hv
    have hvT : T ≤ v := le_trans (le_max_left _ _) hv'.le
    have hv0 : 0 ≤ v := le_trans hT'0 hv'.le
    have := hT v hvT v hv0 le_rfl
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    have := neg_abs_le (w v)
    nlinarith
  rw [← Ioc_union_Ioi_eq_Ioi hT'0]
  exact h1.union h2

lemma tendsto_Fint_stop {c : ℝ} (hc : 0 < c) {w : C(ℝ, ℝ)} (hw : SubLinear w) :
    Tendsto (fun t => Fint c t (stopPiece w t)) atTop (𝓝 (Finf c w)) := by
  have := intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_exp_path hc hw) tendsto_id
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Fint_stop_eq c w ht]
  rfl

lemma Fint_stop_mono (c : ℝ) (w : C(ℝ, ℝ)) {t₁ t₂ : ℝ} (h1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    Fint c t₁ (stopPiece w t₁) ≤ Fint c t₂ (stopPiece w t₂) := by
  rw [Fint_stop_eq c w h1, Fint_stop_eq c w (le_trans h1 h12)]
  have hc := continuous_exp_path c w
  have := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable
      (μ := volume) 0 t₁)
    (hc.intervalIntegrable t₁ t₂)
  have h0 : 0 ≤ ∫ v in t₁..t₂, Real.exp (-(c * v + w v)) :=
    intervalIntegral.integral_nonneg h12 fun _ _ => (Real.exp_pos _).le
  linarith

lemma Fint_stop_le_Finf {c : ℝ} (hc : 0 < c) {w : C(ℝ, ℝ)} (hw : SubLinear w) {t : ℝ}
    (ht : 0 ≤ t) : Fint c t (stopPiece w t) ≤ Finf c w := by
  refine ge_of_tendsto (tendsto_Fint_stop hc hw) ?_
  filter_upwards [eventually_ge_atTop t] with t' ht'
  exact Fint_stop_mono c w ht ht'

lemma Finf_pos {c : ℝ} (hc : 0 < c) {w : C(ℝ, ℝ)} (hw : SubLinear w) : 0 < Finf c w :=
  lt_of_lt_of_le (Fint_pos c one_pos _) (Fint_stop_le_Finf hc hw zero_le_one)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a : Coefficients 2} {Γ : Matrix (Fin 2) (Fin 2) ℝ} {B : Fin 2 → ℝ≥0 → Ω → ℝ}
  {X : ℝ≥0 → State 2 → Ω → State 2}

lemma ae_subLinear (hB : ∀ k, IsBrownianReal (B k) P) (hX : IsFoodChain P a Γ B X) :
    ∀ᵐ ω ∂P, SubLinear (noiseR P a Γ B X ω) := by
  filter_upwards [ae_growth (Γ := Γ) hB, ae_noiseR_eq hX] with ω hg he ε hε
  filter_upwards [hg 0 ε hε] with t ht u hu0 hut
  rw [he u]
  exact ht u hu0 hut

omit [IsProbabilityMeasure P] in
lemma ae_noiseR_zero (hB : ∀ k, IsBrownianReal (B k) P) (hX : IsFoodChain P a Γ B X) :
    ∀ᵐ ω ∂P, noiseR P a Γ B X ω 0 = 0 := by
  have h0 := ae_all_iff.2 fun l => (hB l).toIsPreBrownianReal.eval_zero_ae_eq_zero
  filter_upwards [ae_noiseR_eq hX, h0] with ω he h
  rw [he 0]
  simp [preyNoise, h]

omit [IsProbabilityMeasure P] in
/- The noise path agrees with the noise of the model on `[0, ∞)`. -/
lemma noiseR_eq_noiseOf {ω : Ω} (he : ∀ t : ℝ, noiseR P a Γ B X ω t = preyNoise Γ B t.toNNReal ω)
    (u : ℝ) (_hu : 0 ≤ u) : noiseOf Γ B ω 0 u.toNNReal = noiseR P a Γ B X ω u := by
  rw [he u]
  rfl

lemma measurable_Finf {W : Ω → C(ℝ, ℝ)} (hW : Measurable W) (c : ℝ) :
    Measurable (fun ω => Finf c (W ω)) := by
  have h : StronglyMeasurable (Function.uncurry fun (ω : Ω) (v : ℝ) =>
      Real.exp (-(c * v + W ω v))) := by
    apply Measurable.stronglyMeasurable
    exact Real.measurable_exp.comp ((measurable_const.mul measurable_snd).add
      ((measurable_eval₂ hW).comp measurable_swap)).neg
  exact (h.integral_prod_right (ν := volume.restrict (Ioi 0))).measurable

/- **Convergence of the window means.** -/
lemma tendsto_window_mean {W : Ω → C(ℝ, ℝ)} {σ : ℝ} (hW : IsNoisePath P W σ) {c s : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hsub : ∀ᵐ ω ∂P, SubLinear (W ω)) {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun L : ℕ => ∫ ω, max ((s * Fint c (L + 1) (stopPiece (W ω) (L + 1)))⁻¹ - q) 0 ∂P)
      atTop (𝓝 (∫ ω, max ((s * Finf c (W ω))⁻¹ - q) 0 ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω => (s * Fint c 1 (stopPiece (W ω) 1))⁻¹)
    (fun L => ?_) ((integrable_inv_Fint_stop hW c one_pos).const_mul s⁻¹ |>.congr ?_)
    (fun L => ?_) ?_
  · exact ((((measurable_Fint_stop hW c _).const_mul s).inv.sub_const q).max
      measurable_const).aestronglyMeasurable
  · exact Eventually.of_forall fun ω => by simp [mul_comm]
  · refine Eventually.of_forall fun ω => ?_
    have hF1 : 0 < Fint c 1 (stopPiece (W ω) 1) := Fint_pos c one_pos _
    have hFL : Fint c 1 (stopPiece (W ω) 1) ≤ Fint c ((L : ℝ) + 1) (stopPiece (W ω)
        ((L : ℝ) + 1)) :=
      Fint_stop_mono c (W ω) zero_le_one (by have := L.cast_nonneg (α := ℝ); linarith)
    have hinv : (s * Fint c ((L : ℝ) + 1) (stopPiece (W ω) ((L : ℝ) + 1)))⁻¹ ≤
        (s * Fint c 1 (stopPiece (W ω) 1))⁻¹ :=
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hFL hs.le)
    have hpos : 0 < (s * Fint c ((L : ℝ) + 1) (stopPiece (W ω) ((L : ℝ) + 1)))⁻¹ := by
      have := lt_of_lt_of_le hF1 hFL; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    rcases le_total ((s * Fint c ((L : ℝ) + 1) (stopPiece (W ω) ((L : ℝ) + 1)))⁻¹ - q) 0 with h | h
    · rw [max_eq_right h]; positivity
    · rw [max_eq_left h]
      linarith
  · filter_upwards [hsub] with ω hω
    have hlim := tendsto_Fint_stop hc hω
    have hpos := Finf_pos hc hω
    have h1 : Tendsto (fun L : ℕ => Fint c ((L : ℝ) + 1) (stopPiece (W ω) ((L : ℝ) + 1))) atTop
        (𝓝 (Finf c (W ω))) :=
      hlim.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have h2 := ((h1.const_mul s).inv₀ (by positivity)).sub_const q
    exact h2.max tendsto_const_nhds

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/-!
# The mean bound `E G ≤ c / s`
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
open WantedExt.Biology.StochasticFoodChainWanted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a : Coefficients 2} {Γ : Matrix (Fin 2) (Fin 2) ℝ} {B : Fin 2 → ℝ≥0 → Ω → ℝ}
  {X : ℝ≥0 → State 2 → Ω → State 2}

/- The reversed-time representation of the prey at time `t` from `yStar`. -/
noncomputable def Rrev (c s t : ℝ) (w : C(ℝ, ℝ)) : ℝ :=
  (Real.exp (-(c * t + w t)) + s * ∫ v in (0 : ℝ)..t, Real.exp (-(c * v + w v)))⁻¹

lemma Rrev_pos (c : ℝ) {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : 0 ≤ t) (w : C(ℝ, ℝ)) :
    0 < Rrev c s t w := by
  unfold Rrev
  have : 0 ≤ ∫ v in (0 : ℝ)..t, Real.exp (-(c * v + w v)) :=
    intervalIntegral.integral_nonneg ht fun _ _ => (Real.exp_pos _).le
  have := Real.exp_pos (-(c * t + w t))
  positivity

lemma Rrev_le_exp (c : ℝ) {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : 0 ≤ t) (w : C(ℝ, ℝ)) :
    Rrev c s t w ≤ Real.exp (c * t + w t) := by
  unfold Rrev
  have : 0 ≤ ∫ v in (0 : ℝ)..t, Real.exp (-(c * v + w v)) :=
    intervalIntegral.integral_nonneg ht fun _ _ => (Real.exp_pos _).le
  rw [← inv_inv (Real.exp (c * t + w t)), ← Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (by nlinarith)

lemma measurable_Rrev {W : Ω → C(ℝ, ℝ)} (hW : Measurable W) (c s : ℝ) :
    Measurable (fun p : ℝ × Ω => Rrev c s p.1 (W p.2)) := by
  unfold Rrev
  have h1 : Measurable (fun p : ℝ × Ω => Real.exp (-(c * p.1 + W p.2 p.1))) :=
    Real.measurable_exp.comp ((measurable_const.mul measurable_fst).add (measurable_eval₂ hW)).neg
  have h2 : Measurable (fun p : ℝ × Ω => ∫ v in (0 : ℝ)..p.1, Real.exp (-(c * v + W p.2 v))) := by
    have hcont : Continuous (fun q : ℝ × C(ℝ, ℝ) =>
        ∫ v in (0 : ℝ)..q.1, Real.exp (-(c * v + q.2 v))) := by
      have h : Continuous (Function.uncurry fun (q : ℝ × C(ℝ, ℝ)) (v : ℝ) =>
          Real.exp (-(c * v + q.2 v))) := by fun_prop
      have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (μ := volume) (a₀ := 0) (s := fun q : ℝ × C(ℝ, ℝ) => q.1) h continuous_fst
      exact this
    have hm := hcont.measurable
    have hg : Measurable (fun p : ℝ × Ω => (p.1, W p.2)) :=
      measurable_fst.prodMk (hW.comp measurable_snd)
    have h3 := hm.comp hg
    exact h3
  have h3 : Measurable (fun p : ℝ × Ω => Real.exp (-(c * p.1 + W p.2 p.1)) +
      s * ∫ v in (0 : ℝ)..p.1, Real.exp (-(c * v + W p.2 v))) := h1.add (measurable_const.mul h2)
  exact h3.inv

/- **The prey from `yStar` has the reversed-time law at each time.** -/
lemma integral_prey_eq (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P) (hX : IsFoodChain P a Γ B X)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, X t.toNNReal yStar ω 0 ∂P =
      ∫ ω, Rrev (preyGrowth a Γ) a.selfLimitation t (noiseR P a Γ B X ω) ∂P := by
  set c := preyGrowth a Γ
  set s := a.selfLimitation
  set W := noiseR P a Γ B X
  have hW := isNoisePath_noiseR hB hBindep hX
  set Φ : C(ℝ, ℝ) → ℝ := fun ρ => (Real.exp (-(c * t + ρ t)) + s * Fint c t ρ)⁻¹ with hΦ
  have hΦm : Measurable Φ :=
    ((Real.measurable_exp.comp ((measurable_const.add (ContinuousMap.measurable_eval t)).neg)).add
      (measurable_const.mul (continuous_Fint c t).measurable)).inv
  have hae : ∀ᵐ ω ∂P, X t.toNNReal yStar ω 0 = Φ (revPiece (W ω) t t) := by
    filter_upwards [ae_goodPath hX (face_mem_closedOrthant yStar_mem_face), ae_noiseR_eq hX,
      ae_noiseR_zero hB hX] with ω hy he h0
    have hinv := hy.face_inv (w := W ω) (by simp [yStar]) (by simp [yStar])
      (fun u hu => noiseR_eq_noiseOf he u hu) ht
    have hy0 : yStar 0 = 1 := rfl
    rw [hy0, div_one] at hinv
    simp only [hΦ, revPiece_apply]
    rw [show t - clampTo t t = 0 by rw [clampTo_of_mem ht le_rfl]; ring, h0, sub_zero, ← hinv,
      inv_inv]
    rfl
  rw [integral_congr_ae hae]
  have hmap := hW.map_revPiece ht le_rfl
  calc ∫ ω, Φ (revPiece (W ω) t t) ∂P = ∫ ρ, Φ ρ ∂(P.map (fun ω => revPiece (W ω) t t)) := by
        rw [integral_map (measurable_revPiece hW.meas t t).aemeasurable hΦm.aestronglyMeasurable]
    _ = ∫ ρ, Φ ρ ∂(P.map (fun ω => stopPiece (W ω) t)) := by rw [hmap]
    _ = ∫ ω, Φ (stopPiece (W ω) t) ∂P := by
        rw [integral_map (measurable_stopPiece hW.meas t).aemeasurable hΦm.aestronglyMeasurable]
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only [hΦ, Rrev, stopPiece_apply, clampTo_of_mem ht le_rfl, Fint_stop_eq c _ ht]

omit [IsProbabilityMeasure P] in
lemma integrable_Rrev {W : Ω → C(ℝ, ℝ)} {σ : ℝ} (hW : IsNoisePath P W σ) (c : ℝ) {s : ℝ}
    (hs : 0 < s) {t : ℝ} (ht : 0 ≤ t) : Integrable (fun ω => Rrev c s t (W ω)) P := by
  refine ((hW.integrable_exp ht 1).const_mul (Real.exp (c * t))).mono'
    ((measurable_Rrev hW.meas c s).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Rrev_pos c hs ht _), one_mul, ← Real.exp_add]
  exact Rrev_le_exp c hs ht _

omit [IsProbabilityMeasure P] in
lemma integral_Rrev_le {W : Ω → C(ℝ, ℝ)} {σ : ℝ} (hW : IsNoisePath P W σ) (c : ℝ) {s : ℝ}
    (hs : 0 < s) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, Rrev c s t (W ω) ∂P ≤ Real.exp (c * t + σ * t / 2) := by
  calc ∫ ω, Rrev c s t (W ω) ∂P ≤ ∫ ω, Real.exp (c * t) * Real.exp (1 * W ω t) ∂P := by
        refine integral_mono (integrable_Rrev hW c hs ht)
          ((hW.integrable_exp ht 1).const_mul _) fun ω => ?_
        rw [one_mul, ← Real.exp_add]
        exact Rrev_le_exp c hs ht _
    _ = Real.exp (c * t + σ * t / 2) := by
        rw [integral_const_mul, hW.integral_exp ht 1, ← Real.exp_add]
        congr 1; ring

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/-!
# The mean bound `E G ≤ c / s`: proof
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
open WantedExt.Biology.StochasticFoodChainWanted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a : Coefficients 2} {Γ : Matrix (Fin 2) (Fin 2) ℝ} {B : Fin 2 → ℝ≥0 → Ω → ℝ}
  {X : ℝ≥0 → State 2 → Ω → State 2}

lemma measurable_intervalIntegral_param {F : ℝ → Ω → ℝ}
    (hF : Measurable (fun p : ℝ × Ω => F p.1 p.2)) (a b : ℝ) :
    Measurable (fun ω => ∫ t in a..b, F t ω) := by
  have h : ∀ (s : Set ℝ), Measurable (fun ω => ∫ t in s, F t ω) := by
    intro s
    have h0 : StronglyMeasurable (Function.uncurry fun (ω : Ω) (t : ℝ) => F t ω) :=
      (hF.comp measurable_swap).stronglyMeasurable
    exact (h0.integral_prod_right (ν := volume.restrict s)).measurable
  simp_rw [intervalIntegral]
  exact (h _).sub (h _)

omit [IsProbabilityMeasure P] in
lemma measurable_prey₂ (hX : IsFoodChain P a Γ B X) :
    Measurable (fun p : ℝ × Ω => X p.1.toNNReal yStar p.2 0) :=
  (measurable_pi_apply 0).comp (hX.1.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk
    (measurable_const.prodMk measurable_snd)))

/- **Cesàro means of the expected prey are asymptotically at most `c / s`.** -/
lemma eventually_mean_prey_le (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P) (hX : IsFoodChain P a Γ B X)
    (ha : a.Positive) (hc : 0 < preyGrowth a Γ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∫ t in (1 : ℝ)..n, ∫ ω, X t.toNNReal yStar ω 0 ∂P ≤
      preyGrowth a Γ / a.selfLimitation + ε := by
  intro ε hε
  set c := preyGrowth a Γ
  set s := a.selfLimitation
  have hs : 0 < s := ha.1
  set W := noiseR P a Γ B X
  have hW := isNoisePath_noiseR hB hBindep hX
  set x : ℝ → Ω → ℝ := fun t ω => X t.toNNReal yStar ω 0 with hx
  set h₀ : ℝ → Ω → ℝ := fun t ω => (s * Fint c 1 (revPiece (W ω) t 1))⁻¹ with hh₀
  have hxm : Measurable (fun p : ℝ × Ω => x p.1 p.2) := measurable_prey₂ hX
  have hgc : Continuous (fun ρ : C(ℝ, ℝ) => (s * Fint c 1 ρ)⁻¹) :=
    (continuous_const.mul (continuous_Fint c 1)).inv₀ fun ρ => (mul_pos hs
        (Fint_pos c one_pos ρ)).ne'
  have hhm : Measurable (fun p : ℝ × Ω => h₀ p.1 p.2) :=
    hgc.measurable.comp (measurable_revPiece₂ hW.meas 1)
  set α := ∫ ω, (s * Fint c 1 (stopPiece (W ω) 1))⁻¹ ∂P
  have hgint : Integrable (fun ω => (s * Fint c 1 (stopPiece (W ω) 1))⁻¹) P :=
    ((integrable_inv_Fint_stop hW c one_pos).const_mul s⁻¹).congr
      (Eventually.of_forall fun ω => by simp only [mul_inv]; rfl)
  have hh₀int : ∀ t, 1 ≤ t → Integrable (h₀ t) P ∧ ∫ ω, h₀ t ω ∂P = α := by
    intro t ht
    have hid : IdentDistrib (fun ω => revPiece (W ω) t 1) (fun ω => stopPiece (W ω) 1) P P :=
      ⟨(measurable_revPiece hW.meas t 1).aemeasurable,
        (measurable_stopPiece hW.meas 1).aemeasurable, hW.map_revPiece zero_le_one ht⟩
    have hid' := hid.comp hgc.measurable
    exact ⟨hid'.integrable_iff.2 hgint, hid'.integral_eq⟩
  -- the sequences
  set V : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∫ t in (1 : ℝ)..n, x t ω with hV
  set A : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∫ t in (1 : ℝ)..n, h₀ t ω with hA
  have hVm : ∀ n, Measurable (V n) := fun n =>
    measurable_const.mul (measurable_intervalIntegral_param hxm _ _)
  have hAm : ∀ n, Measurable (A n) := fun n =>
    measurable_const.mul (measurable_intervalIntegral_param hhm _ _)
  -- product integrability of `h₀` on `[1, n]`
  have hprod : ∀ n : ℕ, 1 ≤ n → Integrable (fun p : ℝ × Ω => h₀ p.1 p.2)
      ((volume.restrict (Ioc (1 : ℝ) n)).prod P) := by
    intro n hn
    have : IsFiniteMeasure (volume.restrict (Ioc (1 : ℝ) n)) :=
      isFiniteMeasure_restrict.2 (by simp)
    rw [integrable_prod_iff hhm.aestronglyMeasurable]
    have hae : ∀ᵐ t ∂(volume.restrict (Ioc (1 : ℝ) n)), t ∈ Ioc (1 : ℝ) n :=
      ae_restrict_mem measurableSet_Ioc
    constructor
    · filter_upwards [hae] with t ht using (hh₀int t ht.1.le).1
    · refine (integrable_const α).congr ?_
      filter_upwards [hae] with t ht
      have hpos : ∀ ω, 0 ≤ h₀ t ω := fun ω => by
        simp only [hh₀]; exact (inv_pos.2 (mul_pos hs (Fint_pos c one_pos _))).le
      simp only [Real.norm_eq_abs, abs_of_nonneg (hpos _)]
      exact (hh₀int t ht.1.le).2.symm
  have hAi : ∀ n, Integrable (A n) P := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hA]
    · have : A n = fun ω => (n : ℝ)⁻¹ * ∫ t, h₀ t ω ∂(volume.restrict (Ioc (1 : ℝ) n)) := by
        funext ω
        simp only [hA]
        rw [intervalIntegral.integral_of_le (by exact_mod_cast hn)]
      rw [this]
      exact ((hprod n hn).integral_prod_right).const_mul _
  have hAint : Tendsto (fun n => ∫ ω, A n ω ∂P) atTop (𝓝 α) := by
    have heq : ∀ n : ℕ, 1 ≤ n → ∫ ω, A n ω ∂P = (n : ℝ)⁻¹ * (((n : ℝ) - 1) * α) := by
      intro n hn
      simp only [hA]
      rw [integral_const_mul]
      congr 1
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      simp_rw [intervalIntegral.integral_of_le h1]
      rw [integral_integral_swap (by exact (hprod n hn).swap)]
      rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht => (hh₀int t ht.1.le).2)]
      simp [Real.volume_real_Ioc, max_eq_left (sub_nonneg.2 h1)]
    have hlim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (((n : ℝ) - 1) * α)) atTop (𝓝 α) := by
      have : Tendsto (fun n : ℕ => (1 - (n : ℝ)⁻¹) * α) atTop (𝓝 ((1 - 0) * α)) :=
        (tendsto_const_nhds.sub (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const α
      rw [sub_zero, one_mul] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      field_simp
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (heq n hn).symm
  -- a.s. statements
  have hgood := ae_goodPath hX (face_mem_closedOrthant yStar_mem_face)
  have hy0 : (0 : ℝ) < yStar 0 := by simp [yStar]
  have hy1 : yStar 1 = 0 := rfl
  have hV0 : ∀ n, ∀ᵐ ω ∂P, 0 ≤ V n ω := by
    intro n
    filter_upwards [hgood] with ω hy
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hV]
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
        (intervalIntegral.integral_nonneg h1 fun t _ => (hy.rpath_pos hy0 t).le)
  have hVA : ∀ n, ∀ᵐ ω ∂P, V n ω ≤ A n ω := by
    intro n
    filter_upwards [hgood, ae_noiseR_eq hX] with ω hy he
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hV, hA]
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg n))
      refine intervalIntegral.integral_mono_on h1
        ((continuous_rpath_apply hy.cont 0).intervalIntegrable _ _)
        ((hgc.comp (continuous_revPiece_t _ 1)).intervalIntegrable _ _) fun t ht => ?_
      exact hy.face_le_window ha hy0 hy1 (w := W ω) (fun u hu => noiseR_eq_noiseOf he u hu)
        one_pos ht.1
  have hAlim : ∀ᵐ ω ∂P, Tendsto (fun n => A n ω) atTop (𝓝 α) := by
    have hslln := window_slln hW one_pos hgc (fun ρ => (inv_pos.2 (mul_pos hs
      (Fint_pos c one_pos ρ))).le) hgint
    filter_upwards [hslln] with ω hω
    have h1 := hω.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, h₀ t ω) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (∫ t in (0 : ℝ)..1, h₀ t ω)
    have := h1.sub h2
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (f := fun t => h₀ t ω)
      (μ := volume) (a := 0) (b := 1) (c := n)
      ((hgc.comp (continuous_revPiece_t (W ω) 1)).intervalIntegrable 0 1)
      ((hgc.comp (continuous_revPiece_t (W ω) 1)).intervalIntegrable 1 n)
    change (n : ℝ)⁻¹ * (∫ t in (0 : ℝ)..n, h₀ t ω) - (n : ℝ)⁻¹ * (∫ t in (0 : ℝ)..1, h₀ t ω) =
      (n : ℝ)⁻¹ * ∫ t in (1 : ℝ)..n, h₀ t ω
    rw [← hsplit]
    ring
  have hVlim : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (𝓝 (c / s)) := by
    filter_upwards [hgood, ae_noiseR_eq hX, ae_growth (Γ := Γ) hB] with ω hy he hg
    have hces := hy.face_cesaro ha hy0 hy1 (w := W ω) (fun u hu => noiseR_eq_noiseOf he u hu) hc
      (hg 0)
    have h1 := hces.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, x t ω) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (∫ t in (0 : ℝ)..1, x t ω)
    have := h1.sub h2
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (f := fun t => x t ω)
      (μ := volume) (a := 0) (b := 1) (c := n)
      ((continuous_rpath_apply hy.cont 0).intervalIntegrable 0 1)
      ((continuous_rpath_apply hy.cont 0).intervalIntegrable 1 n)
    change (n : ℝ)⁻¹ * (∫ t in (0 : ℝ)..n, x t ω) - (n : ℝ)⁻¹ * (∫ t in (0 : ℝ)..1, x t ω) =
      (n : ℝ)⁻¹ * ∫ t in (1 : ℝ)..n, x t ω
    rw [← hsplit]
    ring
  have hmain := gen_dct_upper hV0 hVA hVm hAm hAi hAlim hVlim hAint ε hε
  -- Fubini for `V`
  filter_upwards [hmain, eventually_ge_atTop 1] with n hn hn1
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hEx : ∀ t, 0 ≤ t → ∫ ω, x t ω ∂P ≤ Real.exp (c * t + sig0 Γ * t / 2) := fun t ht => by
    rw [integral_prey_eq hB hBindep hX ht]
    exact integral_Rrev_le hW c hs ht
  have hxprod : Integrable (fun p : ℝ × Ω => x p.1 p.2)
      ((volume.restrict (Ioc (1 : ℝ) n)).prod P) := by
    have : IsFiniteMeasure (volume.restrict (Ioc (1 : ℝ) n)) :=
      isFiniteMeasure_restrict.2 (by simp)
    rw [integrable_prod_iff hxm.aestronglyMeasurable]
    have hae : ∀ᵐ t ∂(volume.restrict (Ioc (1 : ℝ) n)), t ∈ Ioc (1 : ℝ) n :=
      ae_restrict_mem measurableSet_Ioc
    constructor
    · exact Eventually.of_forall fun t =>
        hX.2.1 yStar (face_mem_closedOrthant yStar_mem_face) t.toNNReal 0
    · refine (integrable_const (Real.exp (c * n + sig0 Γ * n / 2))).mono'
        (hxm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_
      filter_upwards [hae] with t ht
      have ht0 : 0 ≤ t := by linarith [ht.1]
      have hnn : ∀ᵐ ω ∂P, 0 ≤ x t ω := by
        filter_upwards [hgood] with ω hy using (hy.rpath_pos hy0 t).le
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      rw [integral_congr_ae (g := fun ω => x t ω) (by
        filter_upwards [hnn] with ω h; rw [Real.norm_eq_abs, abs_of_nonneg h])]
      refine (hEx t ht0).trans (Real.exp_le_exp.2 ?_)
      have := sig0_nonneg Γ
      have : c * t ≤ c * n := mul_le_mul_of_nonneg_left ht.2 hc.le
      have : sig0 Γ * t ≤ sig0 Γ * n := mul_le_mul_of_nonneg_left ht.2 (sig0_nonneg Γ)
      linarith
  have hfub : ∫ ω, V n ω ∂P = (n : ℝ)⁻¹ * ∫ t in (1 : ℝ)..n, ∫ ω, x t ω ∂P := by
    simp only [hV]
    rw [integral_const_mul]
    congr 1
    simp_rw [intervalIntegral.integral_of_le h1]
    rw [integral_integral_swap (by exact hxprod.swap)]
  rw [← hfub]
  exact hn

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/-!
# The mean bound, and a.s. occupation limits of face paths
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
open WantedExt.Biology.StochasticFoodChainWanted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a : Coefficients 2} {Γ : Matrix (Fin 2) (Fin 2) ℝ} {B : Fin 2 → ℝ≥0 → Ω → ℝ}
  {X : ℝ≥0 → State 2 → Ω → State 2}

lemma tendsto_Rrev {c s : ℝ} (hc : 0 < c) (hs : 0 < s) {w : C(ℝ, ℝ)} (hw : SubLinear w) :
    Tendsto (fun t => Rrev c s t w) atTop (𝓝 (s * Finf c w)⁻¹) := by
  have hexp : Tendsto (fun t => Real.exp (-(c * t + w t))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-(c / 2) * t)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop
        (show 0 < c / 2 by linarith))
      refine this.congr fun t => ?_
      simp [neg_mul]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun t => (Real.exp_pos _).le) ?_
    filter_upwards [hw (c / 2) (by linarith), eventually_ge_atTop 0] with t ht ht0
    apply Real.exp_le_exp.2
    have := ht t ht0 le_rfl
    have := neg_abs_le (w t)
    nlinarith
  have hint : Tendsto (fun t => ∫ v in (0 : ℝ)..t, Real.exp (-(c * v + w v))) atTop
      (𝓝 (Finf c w)) := by
    refine (tendsto_Fint_stop hc hw).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact Fint_stop_eq c w ht
  have := (hexp.add (hint.const_mul s)).inv₀ (by have := Finf_pos hc hw; positivity)
  rw [zero_add] at this
  exact this

lemma measurable_Rrev_t {W : Ω → C(ℝ, ℝ)} (hW : Measurable W) (c s t : ℝ) :
    Measurable (fun ω => Rrev c s t (W ω)) := by
  have h1 := measurable_Rrev hW c s
  have h2 : Measurable (fun ω : Ω => ((t, ω) : ℝ × Ω)) := measurable_const.prodMk measurable_id
  have h3 := h1.comp h2
  exact h3

/- The candidate stationary prey variable. -/
noncomputable def Gstat (P : Measure Ω) (a : Coefficients 2) (Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → State 2 → Ω → State 2) (ω : Ω) : ℝ :=
  (a.selfLimitation * Finf (preyGrowth a Γ) (noiseR P a Γ B X ω))⁻¹

omit [IsProbabilityMeasure P] in
lemma Gstat_nonneg (ha : a.Positive) (ω : Ω) : 0 ≤ Gstat P a Γ B X ω := by
  unfold Gstat Finf
  have : 0 ≤ ∫ v in Ioi (0 : ℝ), Real.exp (-(preyGrowth a Γ * v + noiseR P a Γ B X ω v)) :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le
  have := ha.1
  positivity

lemma measurable_Gstat (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P) (hX : IsFoodChain P a Γ B X) :
    Measurable (Gstat P a Γ B X) :=
  (measurable_const.mul (measurable_Finf (isNoisePath_noiseR hB hBindep hX).meas _)).inv


/- **The mean bound** `E G ≤ c / s`. -/
theorem mean_bound (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P) (hX : IsFoodChain P a Γ B X)
    (ha : a.Positive) (hc : 0 < preyGrowth a Γ) :
    Integrable (Gstat P a Γ B X) P ∧
      ∫ ω, Gstat P a Γ B X ω ∂P ≤ preyGrowth a Γ / a.selfLimitation := by
  set c := preyGrowth a Γ
  set s := a.selfLimitation
  have hs : 0 < s := ha.1
  set W := noiseR P a Γ B X
  have hW := isNoisePath_noiseR hB hBindep hX
  set ex : ℝ → ℝ := fun t => ∫ ω, X t.toNNReal yStar ω 0 ∂P with hex
  have hex_eq : ∀ t, 0 ≤ t → ex t = ∫ ω, Rrev c s t (W ω) ∂P := fun t ht =>
    integral_prey_eq hB hBindep hX ht
  have hex0 : ∀ t, 0 ≤ t → 0 ≤ ex t := fun t ht => by
    rw [hex_eq t ht]; exact integral_nonneg fun ω => (Rrev_pos c hs ht _).le
  have hexle : ∀ t, 0 ≤ t → ex t ≤ Real.exp (c * t + sig0 Γ * t / 2) := fun t ht => by
    rw [hex_eq t ht]; exact integral_Rrev_le hW c hs ht
  have hexm : Measurable ex := by
    have h0 : StronglyMeasurable (Function.uncurry fun (t : ℝ) (ω : Ω) => X t.toNNReal yStar ω 0) :=
      (measurable_prey₂ hX).stronglyMeasurable
    exact (h0.integral_prod_right (ν := P)).measurable
  -- frequently `E x(t) ≤ c/s + 2ε`
  have hfreq : ∀ ε > 0, ∃ᶠ t in atTop, ex t ≤ c / s + 2 * ε := by
    intro ε hε
    by_contra hcon
    rw [Filter.not_frequently] at hcon
    obtain ⟨T, hT⟩ := eventually_atTop.1 hcon
    set T' := max T 1
    have hT'1 : 1 ≤ T' := le_max_right _ _
    have hmean := eventually_mean_prey_le hB hBindep hX ha hc ε hε
    set K := c / s + 2 * ε
    have hK : 0 < K := by positivity
    obtain ⟨n, hn, hnT, hnbig⟩ := (hmean.and ((eventually_ge_atTop ⌈T'⌉₊).and
      (eventually_gt_atTop ⌈2 * T' * K / ε⌉₊))).exists
    have hn1 : (T' : ℝ) ≤ n := le_trans (Nat.le_ceil T') (by exact_mod_cast hnT)
    have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by linarith) hn1
    have hbig : 2 * T' * K / ε < n := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hnbig)
    -- integrability of `ex` on `[1, n]`
    have hexint : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → IntervalIntegrable ex volume a b := by
      intro a b ha1 hb1
      have hbound : ∀ t ∈ uIcc a b, ‖ex t‖ ≤ Real.exp (c * max a b + sig0 Γ * max a b / 2) := by
        intro t ht
        have ht1 : 1 ≤ t := le_trans (le_min ha1 hb1) ht.1
        rw [Real.norm_eq_abs, abs_of_nonneg (hex0 t (by linarith))]
        refine (hexle t (by linarith)).trans (Real.exp_le_exp.2 ?_)
        have htm : t ≤ max a b := ht.2
        have := mul_le_mul_of_nonneg_left htm hc.le
        have := mul_le_mul_of_nonneg_left htm (sig0_nonneg Γ)
        linarith
      exact (intervalIntegrable_const (c := Real.exp (c * max a b + sig0 Γ * max a b / 2))).mono_fun
        hexm.aestronglyMeasurable.restrict (by
          refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun t ht => ?_)
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact hbound t (uIoc_subset_uIcc ht))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hexint 1 T' le_rfl hT'1)
      (hexint T' n hT'1 (by linarith))
    have h1 : 0 ≤ ∫ t in (1 : ℝ)..T', ex t :=
      intervalIntegral.integral_nonneg hT'1 fun t ht => hex0 t (by linarith [ht.1])
    have h2 : ∫ t in T'..(n : ℝ), K ≤ ∫ t in T'..(n : ℝ), ex t :=
      intervalIntegral.integral_mono_on hn1 intervalIntegrable_const
        (hexint T' n hT'1 (by linarith))
        fun t ht => (not_le.1 (hT t (le_trans (le_max_left _ _) ht.1))).le
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h2
    have hge : (n : ℝ)⁻¹ * ((n - T') * K) ≤ (n : ℝ)⁻¹ * ∫ t in (1 : ℝ)..n, ex t := by
      gcongr
      linarith
    have hcalc : c / s + ε < (n : ℝ)⁻¹ * ((n - T') * K) := by
      rw [lt_inv_mul_iff₀ hnpos]
      have : 2 * T' * K < ε * n := by
        rw [div_lt_iff₀ hε] at hbig; linarith
      nlinarith
    linarith
  -- Fatou
  have hRm : ∀ t, Measurable (fun ω => Rrev c s t (W ω)) := fun t =>
    measurable_Rrev_t hW.meas c s t
  have hfatou := lintegral_liminf_le' (μ := P) (u := (atTop : Filter ℝ))
    (f := fun t ω => ENNReal.ofReal (Rrev c s t (W ω))) fun t => (hRm t).ennreal_ofReal.aemeasurable
  have hlhs : ∫⁻ ω, liminf (fun t => ENNReal.ofReal (Rrev c s t (W ω))) atTop ∂P =
      ∫⁻ ω, ENNReal.ofReal (Gstat P a Γ B X ω) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_subLinear hB hX] with ω hω
    exact ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_Rrev hc hs hω)).liminf_eq
  rw [hlhs] at hfatou
  have hrhs : ∀ᶠ t in atTop, ∫⁻ ω, ENNReal.ofReal (Rrev c s t (W ω)) ∂P = ENNReal.ofReal
      (ex t) := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [hex_eq t ht, ofReal_integral_eq_lintegral_ofReal (integrable_Rrev hW c hs ht)
      (Eventually.of_forall fun ω => (Rrev_pos c hs ht _).le)]
  have hbound : ∀ ε > 0, ∫⁻ ω, ENNReal.ofReal (Gstat P a Γ B X ω) ∂P ≤
      ENNReal.ofReal (c / s + 2 * ε) := by
    intro ε hε
    refine hfatou.trans ?_
    rw [Filter.liminf_congr hrhs]
    exact Filter.liminf_le_of_frequently_le' ((hfreq ε hε).mono fun t ht =>
      ENNReal.ofReal_le_ofReal ht)
  have hGm := measurable_Gstat hB hBindep hX
  have hGi : Integrable (Gstat P a Γ B X) P := by
    refine ⟨hGm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (Gstat_nonneg ha))]
    exact lt_of_le_of_lt (hbound 1 one_pos) ENNReal.ofReal_lt_top
  refine ⟨hGi, ?_⟩
  have hle : ∀ ε > 0, ∫ ω, Gstat P a Γ B X ω ∂P ≤ c / s + 2 * ε := by
    intro ε hε
    have h := hbound ε hε
    rw [← ofReal_integral_eq_lintegral_ofReal hGi (Eventually.of_forall (Gstat_nonneg ha)),
      ENNReal.ofReal_le_ofReal_iff (by have := hc; positivity)] at h
    exact h
  by_contra hcon
  push Not at hcon
  have := hle ((∫ ω, Gstat P a Γ B X ω ∂P - c / s) / 4) (by linarith)
  linarith

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/-!
# A.s. occupation limits of face paths
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
open WantedExt.Biology.StochasticFoodChainWanted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a : Coefficients 2} {Γ : Matrix (Fin 2) (Fin 2) ℝ} {B : Fin 2 → ℝ≥0 → Ω → ℝ}
  {X : ℝ≥0 → State 2 → Ω → State 2}

/- The embedding of the prey axis into the state space. -/
def preyAxis : C(ℝ, State 2) := ⟨fun u => ![u, 0], by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_id
  · exact continuous_const⟩

@[simp] lemma preyAxis_apply (u : ℝ) : preyAxis u = ![u, 0] := rfl

/- **The stationary law on the face**, the law of `(G, 0)`. -/
noncomputable def piStat (P : Measure Ω) (a : Coefficients 2) (Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → State 2 → Ω → State 2) : Measure (State 2) :=
  (P.map (Gstat P a Γ B X)).map preyAxis

lemma continuous_inv_window (c : ℝ) {s : ℝ} (hs : 0 < s) {L : ℝ} (hL : 0 < L) :
    Continuous (fun ρ : C(ℝ, ℝ) => (s * Fint c L ρ)⁻¹) :=
  (continuous_const.mul (continuous_Fint c L)).inv₀ fun ρ => (mul_pos hs (Fint_pos c hL ρ)).ne'

/- **A.s. occupation limits of face paths.** -/
theorem face_occupation (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P) (hX : IsFoodChain P a Γ B X)
    (ha : a.Positive) (hc : 0 < preyGrowth a Γ) :
    ∀ y ∈ face 2 1, ∀ᵐ ω ∂P, OccupationConverges X y ω (piStat P a Γ B X) := by
  intro y hy
  have hy0 : 0 < y 0 := face_zero_pos hy
  have hy1 : y 1 = 0 := face_one_eq hy
  set c := preyGrowth a Γ
  set s := a.selfLimitation
  have hs : 0 < s := ha.1
  set W := noiseR P a Γ B X
  have hW := isNoisePath_noiseR hB hBindep hX
  set G := Gstat P a Γ B X
  have hGm : Measurable G := measurable_Gstat hB hBindep hX
  obtain ⟨hGi, hGmean⟩ := mean_bound hB hBindep hX ha hc
  set ν := P.map G with hν
  have : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have hν0 : ∀ᵐ u ∂ν, 0 ≤ u := by
    rw [hν, ae_map_iff (p := fun u : ℝ => 0 ≤ u) hGm.aemeasurable
      (measurableSet_le measurable_const measurable_id')]
    exact Eventually.of_forall fun ω => Gstat_nonneg ha ω
  have hνi : Integrable id ν := by
    rw [hν, integrable_map_measure aestronglyMeasurable_id hGm.aemeasurable]
    exact hGi
  have hm : ∫ u, u ∂ν ≤ c / s := by
    rw [hν, integral_map (f := fun u : ℝ => u) hGm.aemeasurable aestronglyMeasurable_id]
    exact hGmean
  set aL : ℕ → ℚ → ℝ := fun L q =>
    ∫ ω, max ((s * Fint c ((L : ℝ) + 1) (stopPiece (W ω) ((L : ℝ) + 1)))⁻¹ - q) 0 ∂P with haL
  have hνlim : ∀ q : ℚ, 0 ≤ q → Tendsto (fun L => aL L q) atTop
      (𝓝 (∫ u, max (u - q) 0 ∂ν)) := by
    intro q hq
    have := tendsto_window_mean hW hc hs (ae_subLinear hB hX) (q := (q : ℝ)) (by exact_mod_cast hq)
    rw [hν, integral_map (f := fun u : ℝ => max (u - q) 0) hGm.aemeasurable
      ((measurable_id'.sub_const _).max measurable_const).aestronglyMeasurable]
    exact this
  -- the countably many window laws of large numbers
  have hwin : ∀ᵐ ω ∂P, ∀ L : ℕ, ∀ q : ℚ, 0 ≤ q →
      Tendsto (cesaro (fun t => max ((s * Fint c ((L : ℝ) + 1)
        (revPiece (W ω) t ((L : ℝ) + 1)))⁻¹ - q) 0)) atTop (𝓝 (aL L q)) := by
    refine ae_all_iff.2 fun L => ae_all_iff.2 fun q => ?_
    by_cases hq : 0 ≤ q
    · have hL : (0 : ℝ) < (L : ℝ) + 1 := by positivity
      have hgc : Continuous (fun ρ : C(ℝ, ℝ) => max ((s * Fint c ((L : ℝ) + 1) ρ)⁻¹ - q) 0) :=
        ((continuous_inv_window c hs hL).sub continuous_const).max continuous_const
      have hint : Integrable (fun ω => max ((s * Fint c ((L : ℝ) + 1)
          (stopPiece (W ω) ((L : ℝ) + 1)))⁻¹ - q) 0) P := by
        refine (((integrable_inv_Fint_stop hW c hL).const_mul s⁻¹)).mono'
          (hgc.measurable.comp (measurable_stopPiece hW.meas _)).aestronglyMeasurable
          (Eventually.of_forall fun ω => ?_)
        have hpos : 0 < (s * Fint c ((L : ℝ) + 1) (stopPiece (W ω) ((L : ℝ) + 1)))⁻¹ :=
          inv_pos.2 (mul_pos hs (Fint_pos c hL _))
        have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), mul_inv]
        exact max_le (by rw [← mul_inv]; linarith) (le_of_lt (by rw [← mul_inv]; exact hpos))
      filter_upwards [window_slln hW hL hgc (fun ρ => le_max_right _ _) hint] with ω hω _
      exact hω
    · exact Eventually.of_forall fun ω h => absurd h hq
  filter_upwards [ae_goodPath hX (face_mem_closedOrthant hy), ae_noiseR_eq hX,
    ae_growth (Γ := Γ) hB, hwin] with ω hz he hg hω
  set z : ℝ≥0 → State 2 := fun t => X t y ω
  have hw : ∀ u, 0 ≤ u → noiseOf Γ B ω 0 u.toNNReal = W ω u := fun u hu =>
    noiseR_eq_noiseOf he u hu
  have hxc : Continuous (fun t => rpath z t 0) := continuous_rpath_apply hz.cont 0
  have hsand := sandwich hxc (fun t => (hz.rpath_pos hy0 t).le)
    (fun L t => (s * Fint c ((L : ℝ) + 1) (revPiece (W ω) t ((L : ℝ) + 1)))⁻¹)
    (fun L => (continuous_inv_window c hs (by positivity)).comp (continuous_revPiece_t _ _))
    (fun L t ht => hz.face_le_window ha hy0 hy1 hw (by positivity) ht) ν hν0 hνi aL
    (fun L q hq => hω L q hq) hνlim (hz.face_cesaro ha hy0 hy1 hw hc (hg 0)) hm
  intro F
  set f : ℝ →ᵇ ℝ := F.compContinuous preyAxis
  have hF : ∀ u, F (X u.toNNReal y ω) = f (rpath z u 0) := by
    intro u
    simp only [f, BoundedContinuousFunction.compContinuous_apply, preyAxis_apply]
    congr 1
    funext i
    fin_cases i
    · rfl
    · exact hz.zero _ 1 hy1
  have hint : ∫ v, F v ∂(piStat P a Γ B X) = ∫ u, f u ∂ν := by
    simp only [piStat]
    rw [integral_map preyAxis.continuous.aemeasurable F.continuous.aestronglyMeasurable]
    rfl
  rw [hint]
  apply tendsto_occupation_of_cesaro hz.cont F
  exact (hsand f).congr fun t => by simp only [hF]

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
open WantedExt.Biology.StochasticFoodChainWanted

/- **Regime (ii) modulo invariance of the explicit stationary law.** -/
theorem regime_ii_of_invariant {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (a : Coefficients 2) (ha : a.Positive) (Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P)
    (X : ℝ≥0 → State 2 → Ω → State 2) (hX : IsFoodChain P a Γ B X)
    (h1 : 0 < invasion a Γ 1) (h2 : invasion a Γ 2 < 0)
    (hinv : InvariantOnFace P X 1 (piStat P a Γ B X)) :
    ∃ π : Measure (State 2), InvariantOnFace P X 1 π ∧
      (∀ ν, InvariantOnFace P X 1 ν → ν = π) ∧
      ∀ x ∈ openOrthant 2, ∀ᵐ ω ∂P, OccupationConverges X x ω π := by
  have hc : 0 < preyGrowth a Γ := by rwa [invasion_one] at h1
  exact regime_ii_of_face P a ha Γ B hB X hX h1 h2 _ hinv
    (face_occupation hB hBindep hX ha hc)

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/-!
# The prey-only flow map and its flow identity
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
open WantedExt.Biology.StochasticFoodChainWanted

/- The prey-only flow map at time `t` from `z` driven by `w`, extended by `0` for `z ≤ 0`. -/
noncomputable def Phi (c s t z : ℝ) (w : C(ℝ, ℝ)) : ℝ :=
  max z 0 / (Real.exp (-(c * t + w t)) + max z 0 * s * Fint c t (revPiece w t t))

lemma Fint_nonneg (c : ℝ) {t : ℝ} (ht : 0 ≤ t) (ρ : C(ℝ, ℝ)) : 0 ≤ Fint c t ρ :=
  intervalIntegral.integral_nonneg ht fun _ _ => (Real.exp_pos _).le

lemma Phi_denom_pos (c : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (z : ℝ) (w : C(ℝ, ℝ)) :
    0 < Real.exp (-(c * t + w t)) + max z 0 * s * Fint c t (revPiece w t t) := by
  have := Fint_nonneg c ht (revPiece w t t)
  have := le_max_right z 0
  have := Real.exp_pos (-(c * t + w t))
  positivity

lemma Phi_of_pos (c s t : ℝ) {z : ℝ} (hz : 0 < z) (w : C(ℝ, ℝ)) :
    Phi c s t z w = (Real.exp (-(c * t + w t)) / z + s * Fint c t (revPiece w t t))⁻¹ := by
  unfold Phi
  rw [max_eq_left hz.le]
  field_simp

lemma Phi_nonneg (c : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (z : ℝ) (w : C(ℝ, ℝ)) :
    0 ≤ Phi c s t z w :=
  div_nonneg (le_max_right _ _) (Phi_denom_pos c hs ht z w).le

lemma Phi_pos (c : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {z : ℝ} (hz : 0 < z) (w : C(ℝ, ℝ)) :
    0 < Phi c s t z w :=
  div_pos (lt_max_of_lt_left hz) (Phi_denom_pos c hs ht z w)

lemma continuous_revPiece_w (t ℓ : ℝ) : Continuous (fun w : C(ℝ, ℝ) => revPiece w t ℓ) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hev : Continuous (fun p : C(ℝ, ℝ) × ℝ => p.1 p.2) := continuous_eval
  have hc := continuous_clampTo ℓ
  have h1 : Continuous (fun p : C(ℝ, ℝ) × ℝ => p.1 t) :=
    hev.comp (continuous_fst.prodMk continuous_const)
  have h2 : Continuous (fun p : C(ℝ, ℝ) × ℝ => p.1 (t - clampTo ℓ p.2)) :=
    hev.comp (continuous_fst.prodMk (continuous_const.sub (hc.comp continuous_snd)))
  exact h1.sub h2

lemma continuous_Phi (c : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Continuous (fun p : ℝ × C(ℝ, ℝ) => Phi c s t p.1 p.2) := by
  have hev : Continuous (fun w : C(ℝ, ℝ) => w t) := continuous_eval_const t
  have hF : Continuous (fun w : C(ℝ, ℝ) => Fint c t (revPiece w t t)) :=
    (continuous_Fint c t).comp (continuous_revPiece_w t t)
  unfold Phi
  refine Continuous.div (continuous_fst.max continuous_const) ?_ fun p =>
    (Phi_denom_pos c hs ht p.1 p.2).ne'
  exact (Real.continuous_exp.comp ((continuous_const.add (hev.comp continuous_snd)).neg)).add
    (((continuous_fst.max continuous_const).mul continuous_const).mul (hF.comp continuous_snd))

variable {a : Coefficients 2} {Γ : Matrix (Fin 2) (Fin 2) ℝ}

lemma GoodPath.face_Phi {y : State 2} {e : Fin 2 → ℝ≥0 → ℝ} {z : ℝ≥0 → State 2} {w : C(ℝ, ℝ)}
    (hz : GoodPath a Γ y e z) (hy0 : 0 < y 0) (hy1 : y 1 = 0)
    (hw : ∀ u, 0 ≤ u → e 0 u.toNNReal = w u) {t : ℝ} (ht : 0 ≤ t) :
    rpath z t 0 = Phi (preyGrowth a Γ) a.selfLimitation t (y 0) w := by
  rw [Phi_of_pos _ _ _ hy0, ← hz.face_inv hy0 hy1 hw ht, inv_inv]

/- Splitting the reversed integral at time `u`. -/
lemma Fint_revPiece_add (c : ℝ) (w : C(ℝ, ℝ)) {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    Fint c (u + t) (revPiece w (u + t) (u + t)) =
      Fint c t (revPiece (shiftPiece w u) t t) +
        Real.exp (-(c * t + (w (u + t) - w u))) * Fint c u (revPiece w u u) := by
  unfold Fint
  set f : ℝ → ℝ := fun v => Real.exp (-(c * v + revPiece w (u + t) (u + t) v)) with hf
  have hcont : Continuous f := continuous_exp_path c _
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := t) (c := u + t)
    (hcont.intervalIntegrable (μ := volume) _ _) (hcont.intervalIntegrable _ _)
  have h1 : ∫ v in (0 : ℝ)..t, f v =
      ∫ v in (0 : ℝ)..t, Real.exp (-(c * v + revPiece (shiftPiece w u) t t v)) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le ht] at hv
    have hv' : (0 : ℝ) ≤ t - v := by linarith [hv.2]
    simp only [hf, revPiece_apply, shiftPiece_apply, clampTo_of_mem hv.1 hv.2,
      clampTo_of_mem hv.1 (by linarith [hv.2] : v ≤ u + t), max_eq_left ht, max_eq_left hv']
    have : u + t - v = u + (t - v) := by ring
    rw [this]
    ring_nf
  have h2 : ∫ v in t..(u + t), f v =
      Real.exp (-(c * t + (w (u + t) - w u))) *
        ∫ v in (0 : ℝ)..u, Real.exp (-(c * v + revPiece w u u v)) := by
    have hsub := intervalIntegral.integral_comp_add_left f t (a := 0) (b := u)
    simp only [add_zero] at hsub
    rw [show t + u = u + t by ring] at hsub
    rw [← hsub, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hu] at hv
    simp only [hf, revPiece_apply, clampTo_of_mem hv.1 hv.2,
      clampTo_of_mem (by linarith [hv.1] : 0 ≤ t + v) (by linarith [hv.2] : t + v ≤ u + t)]
    rw [← Real.exp_add]
    have : u + t - (t + v) = u - v := by ring
    rw [this]
    ring_nf
  rw [← hsplit, h1, h2]

/- **Flow identity on the face.** -/
lemma GoodPath.face_flow {y : State 2} {e : Fin 2 → ℝ≥0 → ℝ} {z : ℝ≥0 → State 2}
    {w : C(ℝ, ℝ)} (hz : GoodPath a Γ y e z) (hy0 : 0 < y 0) (hy1 : y 1 = 0)
    (hw : ∀ u, 0 ≤ u → e 0 u.toNNReal = w u) {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    rpath z (u + t) 0 = Phi (preyGrowth a Γ) a.selfLimitation t (rpath z u 0) (shiftPiece w u) := by
  set c := preyGrowth a Γ
  set s := a.selfLimitation
  have hxu : 0 < rpath z u 0 := hz.rpath_pos hy0 u
  have hΔ : shiftPiece w u t = w (u + t) - w u := by
    simp only [shiftPiece_apply, max_eq_left ht]
  have key : (rpath z (u + t) 0)⁻¹ = Real.exp (-(c * t + shiftPiece w u t)) / rpath z u 0 +
      s * Fint c t (revPiece (shiftPiece w u) t t) := by
    rw [hz.face_inv hy0 hy1 hw (by linarith : 0 ≤ u + t), Fint_revPiece_add c w hu ht, hΔ,
      show Real.exp (-(c * t + (w (u + t) - w u))) / rpath z u 0 =
        Real.exp (-(c * t + (w (u + t) - w u))) * (rpath z u 0)⁻¹ from div_eq_mul_inv _ _,
      hz.face_inv hy0 hy1 hw hu]
    have e1 : Real.exp (-(c * (u + t) + w (u + t))) =
        Real.exp (-(c * t + (w (u + t) - w u))) * Real.exp (-(c * u + w u)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1]
    ring
  rw [Phi_of_pos _ _ _ hxu, ← key, inv_inv]

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/-!
# The Markov property of the prey on the face
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
open WantedExt.Biology.StochasticFoodChainWanted

lemma revPiece_stopPiece (w : C(ℝ, ℝ)) {u : ℝ} (hu : 0 ≤ u) :
    revPiece (stopPiece w u) u u = revPiece w u u := by
  ext r
  simp only [revPiece_apply, stopPiece_apply]
  have h0 := clampTo_nonneg u r
  have h1 := clampTo_le hu r
  rw [clampTo_of_mem hu le_rfl, clampTo_of_mem (by linarith) (by linarith)]

lemma Phi_stopPiece (c s : ℝ) {u : ℝ} (hu : 0 ≤ u) (z : ℝ) (w : C(ℝ, ℝ)) :
    Phi c s u z (stopPiece w u) = Phi c s u z w := by
  unfold Phi
  rw [revPiece_stopPiece w hu]
  simp only [stopPiece_apply, clampTo_of_mem hu le_rfl]

lemma toNNReal_max_zero (r : ℝ) : (max r 0).toNNReal = r.toNNReal := by
  rcases le_total 0 r with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, Real.toNNReal_zero, Real.toNNReal_of_nonpos h]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a : Coefficients 2} {Γ : Matrix (Fin 2) (Fin 2) ℝ} {B : Fin 2 → ℝ≥0 → Ω → ℝ}
  {X : ℝ≥0 → State 2 → Ω → State 2}

omit [IsProbabilityMeasure P] in
lemma ae_shiftPiece_zero (hB : ∀ k, IsBrownianReal (B k) P) (hX : IsFoodChain P a Γ B X) :
    ∀ᵐ ω ∂P, shiftPiece (noiseR P a Γ B X ω) 0 = noiseR P a Γ B X ω := by
  filter_upwards [ae_noiseR_zero hB hX] with ω h0
  ext r
  rw [shiftPiece_apply, zero_add, h0, sub_zero, noiseR_apply, noiseR_apply, toNNReal_max_zero]

lemma face_state_eq {y : State 2} (hy1 : y 1 = 0) {e : Fin 2 → ℝ≥0 → ℝ} {z : ℝ≥0 → State 2}
    (hz : GoodPath a Γ y e z) (t : ℝ) : z t.toNNReal = preyAxis (rpath z t 0) := by
  funext i
  fin_cases i
  · rfl
  · exact hz.zero _ 1 hy1

omit [IsProbabilityMeasure P] in
/- The transition integral of a face start through the explicit flow map. -/
lemma integral_face_transition (hX : IsFoodChain P a Γ B X)
    (t : ℝ≥0) {z : State 2} (hz : z ∈ face 2 1) (f : State 2 →ᵇ ℝ) :
    ∫ ω, f (X t z ω) ∂P = ∫ ω, f (preyAxis (Phi (preyGrowth a Γ) a.selfLimitation t (z 0)
      (noiseR P a Γ B X ω))) ∂P := by
  refine integral_congr_ae ?_
  filter_upwards [ae_goodPath hX (face_mem_closedOrthant hz), ae_noiseR_eq hX] with ω hy he
  have h := face_state_eq (face_one_eq hz) hy (t : ℝ)
  rw [Real.toNNReal_coe] at h
  have h2 := hy.face_Phi (face_zero_pos hz) (face_one_eq hz)
    (fun u hu => noiseR_eq_noiseOf he u hu) (NNReal.coe_nonneg t)
  rw [h, h2]

lemma continuous_Phi_left (c : ℝ) {s T : ℝ} (hs : 0 ≤ s) (hT : 0 ≤ T) (w : C(ℝ, ℝ)) :
    Continuous (fun z => Phi c s T z w) := by
  have h := (continuous_Phi c hs hT).comp (Continuous.prodMk continuous_id
    (continuous_const (y := w)))
  exact h

lemma continuous_Phi_right (c : ℝ) {s T : ℝ} (hs : 0 ≤ s) (hT : 0 ≤ T) (z : ℝ) :
    Continuous (fun w : C(ℝ, ℝ) => Phi c s T z w) := by
  have h := (continuous_Phi c hs hT).comp (Continuous.prodMk (continuous_const (y := z))
    continuous_id)
  exact h

lemma continuous_f_Phi_right (c : ℝ) {s T : ℝ} (hs : 0 ≤ s) (hT : 0 ≤ T) (z : ℝ)
    (f : State 2 →ᵇ ℝ) : Continuous (fun w : C(ℝ, ℝ) => f (preyAxis (Phi c s T z w))) := by
  have h := f.continuous.comp (preyAxis.continuous.comp (continuous_Phi_right c hs hT z))
  exact h

lemma continuous_f_Phi_left (c : ℝ) {s T : ℝ} (hs : 0 ≤ s) (hT : 0 ≤ T) (w : C(ℝ, ℝ))
    (f : State 2 →ᵇ ℝ) : Continuous (fun z : ℝ => f (preyAxis (Phi c s T z w))) := by
  have h := f.continuous.comp (preyAxis.continuous.comp (continuous_Phi_left c hs hT w))
  exact h

/- The averaged transition function on the prey axis. -/
noncomputable def gTrans (P : Measure Ω) (W : Ω → C(ℝ, ℝ)) (c s T : ℝ) (f : State 2 →ᵇ ℝ)
    (z₀ : ℝ) : ℝ :=
  ∫ ω, f (preyAxis (Phi c s T z₀ (W ω))) ∂P

lemma continuous_gTrans {W : Ω → C(ℝ, ℝ)} (hW : Measurable W) (c : ℝ) {s T : ℝ} (hs : 0 ≤ s)
    (hT : 0 ≤ T) (f : State 2 →ᵇ ℝ) : Continuous (gTrans P W c s T f) := by
  refine continuous_of_dominated (bound := fun _ => ‖f‖) (fun z₀ => ?_)
    (fun z₀ => Eventually.of_forall fun ω => f.norm_coe_le_norm _) (integrable_const _)
    (Eventually.of_forall fun ω => continuous_f_Phi_left c hs hT (W ω) f)
  have h1 := (continuous_f_Phi_right c hs hT z₀ f).measurable.comp hW
  exact h1.aestronglyMeasurable

lemma abs_gTrans_le {W : Ω → C(ℝ, ℝ)} (c s T : ℝ) (f : State 2 →ᵇ ℝ) (z₀ : ℝ) :
    |gTrans P W c s T f z₀| ≤ ‖f‖ := by
  unfold gTrans
  calc |∫ ω, f (preyAxis (Phi c s T z₀ (W ω))) ∂P| ≤ ∫ ω, ‖f‖ ∂P := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le (integrable_const _)
          (Eventually.of_forall fun ω => f.norm_coe_le_norm _)
    _ = ‖f‖ := by simp

/- **Markov property of the prey on the face.** -/
theorem markov_face (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P) (hX : IsFoodChain P a Γ B X)
    (ha : a.Positive) (f : State 2 →ᵇ ℝ) {u T : ℝ} (hu : 0 ≤ u) (hT : 0 ≤ T) :
    ∫ ω, f (X (u + T).toNNReal yStar ω) ∂P =
      ∫ ω, gTrans P (noiseR P a Γ B X) (preyGrowth a Γ) a.selfLimitation T f
        (X u.toNNReal yStar ω 0) ∂P := by
  set c := preyGrowth a Γ
  set s := a.selfLimitation
  have hs : 0 ≤ s := ha.1.le
  set W := noiseR P a Γ B X
  have hW := isNoisePath_noiseR hB hBindep hX
  have hPhi := continuous_Phi c hs hT
  have hPhiu := continuous_Phi c hs hu
  set H : C(ℝ, ℝ) × C(ℝ, ℝ) → ℝ := fun p => f (preyAxis (Phi c s T (Phi c s u 1 p.1) p.2))
    with hH
  have hHc : Continuous H := by
    have h1 := (continuous_Phi_right c hs hu 1).comp
      (continuous_fst (X := C(ℝ, ℝ)) (Y := C(ℝ, ℝ)))
    have h2 := hPhi.comp (Continuous.prodMk h1 continuous_snd)
    have h3 := f.continuous.comp (preyAxis.continuous.comp h2)
    exact h3
  have hHm : Measurable H := hHc.measurable
  have hy0 : (0 : ℝ) < yStar 0 := by simp [yStar]
  have hy1 : yStar 1 = 0 := rfl
  -- pathwise representation
  have hae : ∀ᵐ ω ∂P, f (X (u + T).toNNReal yStar ω) =
      H (stopPiece (W ω) u, shiftPiece (W ω) u) := by
    filter_upwards [ae_goodPath hX (face_mem_closedOrthant yStar_mem_face), ae_noiseR_eq hX]
      with ω hy he
    have hw : ∀ v, 0 ≤ v → noiseOf Γ B ω 0 v.toNNReal = W ω v := fun v hv =>
      noiseR_eq_noiseOf he v hv
    rw [face_state_eq hy1 hy (u + T), hy.face_flow hy0 hy1 hw hu hT,
      hy.face_Phi hy0 hy1 hw hu]
    simp only [hH, Phi_stopPiece c s hu]
    rfl
  have hae2 : ∀ᵐ ω ∂P, gTrans P W c s T f (X u.toNNReal yStar ω 0) =
      gTrans P W c s T f (Phi c s u 1 (stopPiece (W ω) u)) := by
    filter_upwards [ae_goodPath hX (face_mem_closedOrthant yStar_mem_face), ae_noiseR_eq hX]
      with ω hy he
    have hw : ∀ v, 0 ≤ v → noiseOf Γ B ω 0 v.toNNReal = W ω v := fun v hv =>
      noiseR_eq_noiseOf he v hv
    have := hy.face_Phi hy0 hy1 hw hu
    rw [Phi_stopPiece c s hu]
    exact congrArg _ this
  rw [integral_congr_ae hae, integral_congr_ae hae2]
  -- independence
  have hstop := measurable_stopPiece hW.meas u
  have hshift := measurable_shiftPiece hW.meas u
  have hind := hW.indepFun_stop_shift hu
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hstop.aemeasurable
    hshift.aemeasurable).1 hind
  have hlaw : P.map (fun ω => shiftPiece (W ω) u) = P.map W := by
    rw [hW.map_shiftPiece hu]
    exact Measure.map_congr (ae_shiftPiece_zero hB hX)
  have hHint : Integrable H ((P.map (fun ω => stopPiece (W ω) u)).prod
      (P.map (fun ω => shiftPiece (W ω) u))) :=
    (integrable_const ‖f‖).mono' hHm.aestronglyMeasurable
      (Eventually.of_forall fun p => f.norm_coe_le_norm _)
  calc ∫ ω, H (stopPiece (W ω) u, shiftPiece (W ω) u) ∂P
      = ∫ p, H p ∂(P.map (fun ω => (stopPiece (W ω) u, shiftPiece (W ω) u))) := by
        rw [integral_map (hstop.prodMk hshift).aemeasurable hHm.aestronglyMeasurable]
    _ = ∫ p, H p ∂((P.map (fun ω => stopPiece (W ω) u)).prod
          (P.map (fun ω => shiftPiece (W ω) u))) := by rw [hmap]
    _ = ∫ ρ, ∫ w, H (ρ, w) ∂(P.map (fun ω => shiftPiece (W ω) u))
          ∂(P.map (fun ω => stopPiece (W ω) u)) := integral_prod _ hHint
    _ = ∫ ρ, gTrans P W c s T f (Phi c s u 1 ρ) ∂(P.map (fun ω => stopPiece (W ω) u)) := by
        congr 1
        funext ρ
        have hm1 : Measurable (fun w : C(ℝ, ℝ) => H (ρ, w)) := by
          have hpair : Measurable (fun w : C(ℝ, ℝ) => (ρ, w)) :=
            measurable_const.prodMk measurable_id
          have h := hHm.comp hpair
          exact h
        rw [hlaw, integral_map (f := fun w : C(ℝ, ℝ) => H (ρ, w)) hW.meas.aemeasurable
          hm1.aestronglyMeasurable]
        rfl
    _ = ∫ ω, gTrans P W c s T f (Phi c s u 1 (stopPiece (W ω) u)) ∂P := by
        rw [integral_map hstop.aemeasurable]
        have h := (continuous_gTrans (P := P) hW.meas c hs hT f).comp
            (continuous_Phi_right c hs hu 1)
        exact h.aestronglyMeasurable

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/-!
# Invariance of the explicit stationary law on the face
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
open WantedExt.Biology.StochasticFoodChainWanted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a : Coefficients 2} {Γ : Matrix (Fin 2) (Fin 2) ℝ} {B : Fin 2 → ℝ≥0 → Ω → ℝ}
  {X : ℝ≥0 → State 2 → Ω → State 2}

lemma integral_bind_transKernel
    (hXm : Measurable (fun z : ℝ≥0 × State 2 × Ω => X z.1 z.2.1 z.2.2)) (t : ℝ≥0)
    (π : Measure (State 2)) [IsProbabilityMeasure π] (f : State 2 →ᵇ ℝ) :
    ∫ y, f y ∂(transKernel (P := P) hXm t ∘ₘ π) = ∫ z, ∫ ω, f (X t z ω) ∂P ∂π := by
  set κ := transKernel (P := P) hXm t
  have hm := measurable_X_t hXm t
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
  · simp only [Kernel.const_apply]
    congr 1
    funext z
    change ∫ y, f y ∂(Measure.map (X t z) P) = _
    have hXz : Measurable (X t z) := hm.comp (measurable_const.prodMk measurable_id)
    rw [integral_map hXz.aemeasurable f.continuous.aestronglyMeasurable]
  · rw [← Measure.comp_eq_comp_const_apply]
    exact f.integrable _

lemma measurableSet_face : MeasurableSet (face 2 1) := by
  have : face 2 1 = {y : State 2 | 0 < y 0} ∩ {y | y 1 = 0} := by
    ext y
    constructor
    · intro hy; exact ⟨face_zero_pos hy, face_one_eq hy⟩
    · rintro ⟨h0, h1⟩ k
      fin_cases k
      · exact ⟨fun _ => h0, fun h => absurd h (by norm_num)⟩
      · exact ⟨fun h => absurd h (by norm_num), fun _ => h1⟩
  rw [this]
  exact (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
    (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const)

lemma preyAxis_mem_face {u : ℝ} (hu : 0 < u) : preyAxis u ∈ face 2 1 := by
  intro k
  fin_cases k
  · exact ⟨fun _ => hu, fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd h (by norm_num), fun _ => rfl⟩

lemma shift_bound {h : ℝ → ℝ} (hi : ∀ a b : ℝ, IntervalIntegrable h volume a b) {K T : ℝ}
    (hT : 0 ≤ T) (hb : ∀ u, ‖h u‖ ≤ K) (n : ℝ) :
    |(∫ u in T..(n + T), h u) - ∫ u in (0 : ℝ)..n, h u| ≤ 2 * T * K := by
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi T (n + T))
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hi 0 n) (hi n (n + T))
  have heq : (∫ u in T..(n + T), h u) - ∫ u in (0 : ℝ)..n, h u =
      (∫ u in n..(n + T), h u) - ∫ u in (0 : ℝ)..T, h u := by linarith
  have b1 : ‖∫ u in n..(n + T), h u‖ ≤ K * |n + T - n| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => hb u
  have b2 : ‖∫ u in (0 : ℝ)..T, h u‖ ≤ K * |T - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => hb u
  rw [show n + T - n = T by ring, abs_of_nonneg hT, Real.norm_eq_abs] at b1
  rw [sub_zero, abs_of_nonneg hT, Real.norm_eq_abs] at b2
  rw [heq]
  calc |(∫ u in n..(n + T), h u) - ∫ u in (0 : ℝ)..T, h u|
      ≤ |∫ u in n..(n + T), h u| + |∫ u in (0 : ℝ)..T, h u| := abs_sub _ _
    _ ≤ 2 * T * K := by linarith

/- **Invariance of `π` on the face.** -/
theorem invariant_piStat (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P) (hX : IsFoodChain P a Γ B X)
    (ha : a.Positive) (hc : 0 < preyGrowth a Γ) :
    InvariantOnFace P X 1 (piStat P a Γ B X) := by
  set c := preyGrowth a Γ
  set s := a.selfLimitation
  have hs : 0 ≤ s := ha.1.le
  set W := noiseR P a Γ B X
  have hW := isNoisePath_noiseR hB hBindep hX
  set G := Gstat P a Γ B X
  have hGm : Measurable G := measurable_Gstat hB hBindep hX
  set π := piStat P a Γ B X with hπ
  have hπp : IsProbabilityMeasure π := by
    rw [hπ, piStat]; infer_instance
  -- `G > 0` a.s.
  have hGpos : ∀ᵐ ω ∂P, 0 < G ω := by
    filter_upwards [ae_subLinear hB hX] with ω hω
    exact inv_pos.2 (mul_pos ha.1 (Finf_pos hc hω))
  have hface : π (face 2 1) = 1 := by
    have hmeasF := preyAxis.continuous.measurable measurableSet_face
    rw [hπ, piStat, Measure.map_apply preyAxis.continuous.measurable measurableSet_face,
      Measure.map_apply hGm hmeasF]
    refine (prob_compl_eq_zero_iff (hmeasF.preimage hGm)).1 ?_
    have h := hGpos.mono fun ω hω => (preyAxis_mem_face hω : G ω ∈ preyAxis ⁻¹' face 2 1)
    exact ae_iff.1 h
  refine ⟨hπp, hface, fun t A hA => ?_⟩
  set κ := transKernel (P := P) hX.1 t
  set T : ℝ := (t : ℝ) with hTdef
  have hT : 0 ≤ T := NNReal.coe_nonneg t
  -- the core identity
  have hcore : ∀ f : State 2 →ᵇ ℝ, ∫ y, f y ∂(κ ∘ₘ π) = ∫ y, f y ∂π := by
    intro f
    rw [integral_bind_transKernel hX.1 t π f]
    set g := gTrans P W c s T f
    have hgc : Continuous g := continuous_gTrans hW.meas c hs hT f
    have hgb : ∀ z₀, |g z₀| ≤ ‖f‖ := fun z₀ => abs_gTrans_le c s T f z₀
    have hπface : ∀ᵐ z ∂π, z ∈ face 2 1 := by
      rw [ae_iff]
      have : {z | ¬ z ∈ face 2 1} = (face 2 1)ᶜ := rfl
      rw [this, measure_compl measurableSet_face (measure_ne_top _ _), hface, measure_univ,
        tsub_self]
    have hstep1 : ∫ z, ∫ ω, f (X t z ω) ∂P ∂π = ∫ z, g (z 0) ∂π := by
      refine integral_congr_ae ?_
      filter_upwards [hπface] with z hz
      exact integral_face_transition hX t hz f
    rw [hstep1]
    -- the bounded continuous function `z ↦ g (z 0)`
    let Gb : State 2 →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun z => g (z 0), hgc.comp (continuous_apply 0)⟩ (2 * ‖f‖) fun z w => by
        simp only [ContinuousMap.coe_mk, Real.dist_eq]
        have := hgb (z 0); have := hgb (w 0)
        rw [abs_le] at *
        constructor <;> linarith
    change ∫ z, Gb z ∂π = _
    -- Cesàro means of expectations along the path from `yStar`
    set y := yStar
    have hy : y ∈ face 2 1 := yStar_mem_face
    have hφm : ∀ φ : State 2 →ᵇ ℝ, Measurable (fun p : ℝ × Ω => φ (X p.1.toNNReal y p.2)) :=
      fun φ => φ.continuous.measurable.comp (hX.1.comp ((measurable_real_toNNReal.comp
        measurable_fst).prodMk (measurable_const.prodMk measurable_snd)))
    set Mn : (State 2 →ᵇ ℝ) → ℕ → ℝ := fun φ n =>
      ∫ ω, cesaro (fun u => φ (X u.toNNReal y ω)) n ∂P with hMn
    have hlim : ∀ φ : State 2 →ᵇ ℝ, Tendsto (Mn φ) atTop (𝓝 (∫ z, φ z ∂π)) := by
      intro φ
      have hD := tendsto_integral_of_dominated_convergence (μ := P)
        (F := fun (n : ℕ) ω => cesaro (fun u => φ (X u.toNNReal y ω)) n)
        (f := fun _ => ∫ z, φ z ∂π) (fun _ => ‖φ‖)
        (fun n => (measurable_const.mul (measurable_intervalIntegral_param (hφm φ) _ _)
          ).aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall fun ω => by
          rcases (Nat.cast_nonneg (α := ℝ) n).lt_or_eq with hn | hn
          · simp only [cesaro, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hn]
            rw [inv_mul_le_iff₀ hn]
            calc |∫ u in (0 : ℝ)..(n : ℝ), φ (X u.toNNReal y ω)|
                ≤ ‖φ‖ * |(n : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const
                  fun u _ => φ.norm_coe_le_norm _
              _ = (n : ℝ) * ‖φ‖ := by rw [sub_zero, abs_of_pos hn, mul_comm]
          · simp [cesaro, ← hn])
        (by
          filter_upwards [ae_goodPath hX (face_mem_closedOrthant hy),
            face_occupation hB hBindep hX ha hc y hy] with ω hgood hocc
          exact (cesaro_of_occupation hgood.cont φ (hocc φ)).comp tendsto_natCast_atTop_atTop)
      simpa using hD
    -- expectations along the path
    set m : (State 2 →ᵇ ℝ) → ℝ → ℝ := fun φ u => ∫ ω, φ (X u.toNNReal y ω) ∂P with hm
    have hmm : ∀ φ : State 2 →ᵇ ℝ, Measurable (m φ) := fun φ =>
      ((hφm φ).stronglyMeasurable.integral_prod_right (ν := P)).measurable
    have hmb : ∀ φ : State 2 →ᵇ ℝ, ∀ u, ‖m φ u‖ ≤ ‖φ‖ := fun φ u => by
      calc ‖m φ u‖ ≤ ∫ ω, ‖φ (X u.toNNReal y ω)‖ ∂P := norm_integral_le_integral_norm _
        _ ≤ ∫ ω, ‖φ‖ ∂P := integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun ω => φ.norm_coe_le_norm _)
        _ = ‖φ‖ := by simp
    have hmi : ∀ φ : State 2 →ᵇ ℝ, ∀ a b : ℝ, IntervalIntegrable (m φ) volume a b :=
      fun φ a b => (intervalIntegrable_const (c := ‖φ‖)).mono_fun (hmm φ).aestronglyMeasurable
        (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs (‖φ‖), abs_of_nonneg (norm_nonneg _)]; exact hmb φ u)
    have hMn_eq : ∀ φ : State 2 →ᵇ ℝ, ∀ n : ℕ, Mn φ n = (n : ℝ)⁻¹ * ∫ u in (0 : ℝ)..n, m φ u := by
      intro φ n
      simp only [hMn, cesaro]
      rw [integral_const_mul]
      congr 1
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) n)) :=
        isFiniteMeasure_restrict.2 (by simp)
      simp_rw [intervalIntegral.integral_of_le (Nat.cast_nonneg (α := ℝ) n)]
      refine integral_integral_swap ?_
      refine (integrable_const ‖φ‖).mono' ((hφm φ).comp measurable_swap).aestronglyMeasurable
        (Eventually.of_forall fun p => φ.norm_coe_le_norm _)
    -- Markov: `m Gb u = m f (u + T)`
    have hmark : ∀ u, 0 ≤ u → m Gb u = m f (u + T) := by
      intro u hu
      simp only [hm]
      rw [markov_face hB hBindep hX ha f hu hT]
      rfl
    have hdiff : Tendsto (fun n => Mn Gb n - Mn f n) atTop (𝓝 0) := by
      have hbound : ∀ n : ℕ, 0 < n → |Mn Gb n - Mn f n| ≤ (n : ℝ)⁻¹ * (2 * T * ‖f‖) := by
        intro n hn
        have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
        rw [hMn_eq, hMn_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hn')]
        refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hn').le
        have hshift : ∫ u in (0 : ℝ)..n, m Gb u = ∫ u in T..(n + T), m f u := by
          have h0 := intervalIntegral.integral_comp_add_right (fun u => m f u) T
            (a := 0) (b := (n : ℝ))
          rw [zero_add] at h0
          rw [← h0]
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [uIcc_of_le hn'.le] at hu
          exact hmark u hu.1
        rw [hshift]
        exact shift_bound (hmi f) hT (hmb f) n
      have hlim0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (2 * T * ‖f‖)) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2 * T * ‖f‖)
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
        (Eventually.of_forall fun n => abs_nonneg _) ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact hbound n hn
    have h1 := hlim Gb
    have h2 := (hlim f).add hdiff
    rw [add_zero] at h2
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    ring
  have hbind : κ ∘ₘ π = π := by
    have : IsProbabilityMeasure (κ ∘ₘ π) := by infer_instance
    exact ext_of_forall_integral_eq_of_IsFiniteMeasure hcore
  have := congrArg (fun μ : Measure (State 2) => μ A) hbind
  rw [Measure.bind_apply hA κ.measurable.aemeasurable] at this
  exact this

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
/-!
# The two-species clause of `persistence_extinction`, without the `logRate` parts
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
open WantedExt.Biology.StochasticFoodChainWanted

/- **Regime (ii)**: a unique invariant law on the prey face, and a.s. convergence of the
occupation measures to it from every interior start. -/
theorem regime_ii {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a : Coefficients 2) (ha : a.Positive) (Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P)
    (X : ℝ≥0 → State 2 → Ω → State 2) (hX : IsFoodChain P a Γ B X)
    (h1 : 0 < invasion a Γ 1) (h2 : invasion a Γ 2 < 0) :
    ∃ π : Measure (State 2), InvariantOnFace P X 1 π ∧
      (∀ ν, InvariantOnFace P X 1 ν → ν = π) ∧
      ∀ x ∈ openOrthant 2, ∀ᵐ ω ∂P, OccupationConverges X x ω π := by
  have hc : 0 < preyGrowth a Γ := by rwa [invasion_one] at h1
  exact regime_ii_of_invariant P a ha Γ B hB hBindep X hX h1 h2
    (invariant_piStat hB hBindep hX ha hc)

/- **The `n = 2` clause of `persistence_extinction` without the `logRate` parts**, under
exactly the hypotheses of `persistence_extinction` with `n = 2`. -/
theorem two_species_occupation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (a : Coefficients 2) (ha : a.Positive)
    (Γ : Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P)
    (X : ℝ≥0 → State 2 → Ω → State 2) (hX : IsFoodChain P a Γ B X) :
    (invasion a Γ 1 ≤ 0 → ∀ x ∈ openOrthant 2, ∀ᵐ ω ∂P,
        OccupationConverges X x ω (Measure.dirac (0 : State 2))) ∧
      (0 < invasion a Γ 1 → invasion a Γ 2 < 0 →
        ∃ π : Measure (State 2), InvariantOnFace P X 1 π ∧
          (∀ ν, InvariantOnFace P X 1 ν → ν = π) ∧
          ∀ x ∈ openOrthant 2, ∀ᵐ ω ∂P, OccupationConverges X x ω π) :=
  ⟨fun h1 => regime_i P a ha Γ B hB X hX h1,
    fun h1 h2 => regime_ii P a ha Γ B hB hBindep X hX h1 h2⟩

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation
end
