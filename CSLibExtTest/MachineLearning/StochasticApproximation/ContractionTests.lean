/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.StochasticApproximation.Contraction
public import CSLibExt.Algorithms.Lean.MDP.QBellman
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Tests for convergence of asynchronous stochastic approximation under a contraction

* `tC1_tendsto`: Theorem 3 applies to the halving map on the one-point space with harmonic
  steps, zero noise and no delays, with limit `1 ≠ 0`;
* `tC2_assumption5_halving`, `tC3_unique`: Assumption 5 and fixed-point uniqueness on the
  halving map;
* `contraction_needs_delay_limit`, `contraction_needs_beta_lt_one`: Assumption 1 and `β < 1`
  are necessary;
* `tX3_prod_three`: the shifting product at three factors;
* `tC6_qlearning_consumer`: Theorem 3 instantiated at the Q-form operator with no adapter.
-/

@[expose] public section

namespace Cslib.MachineLearning.ContractionTests

open MeasureTheory Filter Topology
open scoped ENNReal
open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging
open Cslib.MachineLearning.StochasticApproximation.ScaledIterate
open Cslib.MachineLearning.StochasticApproximation.Boundedness
open Cslib.MachineLearning.StochasticApproximation.Contraction

/-! ### Shared models (copied from the scaled-iterate tests) -/

def unitWeight : Unit → ℝ := fun _ => 1

/-- The constant filtration of the one-point space. -/
def unitFiltration : Filtration ℕ (inferInstance : MeasurableSpace Unit) := ⊤

/-- Harmonic step sizes `α t = 1 / (t + 1)`. -/
noncomputable def harmonicStep {ι Ω : Type*} : ι → ℕ → Ω → ℝ := fun _ t _ => 1 / ((t : ℝ) + 1)

theorem harmonicStep_mem {ι Ω : Type*} (i : ι) (t : ℕ) (ω : Ω) :
    harmonicStep i t ω ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [harmonicStep, Set.mem_Icc]
  have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hle : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have hn := Nat.cast_nonneg (α := ℝ) t
    linarith
  exact ⟨le_of_lt (one_div_pos.mpr hpos), (div_le_one hpos).mpr hle⟩

theorem harmonicStep_tendsto {ι Ω : Type*} (i : ι) (ω : Ω) :
    Tendsto (fun n => ∑ t ∈ Finset.range n, harmonicStep i t ω) atTop atTop := by
  simpa [harmonicStep] using
    Real.tendsto_sum_range_one_div_nat_succ_atTop

private theorem sa_t_sq_aux (n : ℕ) :
    ∑ t ∈ Finset.range n, (1 / ((t : ℝ) + 1)) ^ 2 ≤
      2 - 2 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by
      push_cast
      ring
    rw [hcast]
    have hterm : (1 / ((n : ℝ) + 1)) ^ 2 ≤
        2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 2) := by
      have h1n : (n : ℝ) + 1 ≠ 0 := ne_of_gt h1
      have h2n : (n : ℝ) + 2 ≠ 0 := ne_of_gt h2
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith

theorem harmonicStep_sq_le {ι Ω : Type*} (i : ι) (ω : Ω) (n : ℕ) :
    ∑ t ∈ Finset.range n, harmonicStep i t ω ^ 2 ≤ 2 := by
  simp only [harmonicStep]
  calc ∑ t ∈ Finset.range n, (1 / ((t : ℝ) + 1)) ^ 2
      ≤ 2 - 2 / ((n : ℝ) + 1) := sa_t_sq_aux n
    _ ≤ 2 := by
      have hnn : (0 : ℝ) ≤ 2 / ((n : ℝ) + 1) := by positivity
      linarith

/-- Every function on the one-point space is strongly measurable, for every σ-algebra. -/
theorem stronglyMeasurable_unit {m : MeasurableSpace Unit} {β : Type*} [TopologicalSpace β]
    (f : Unit → β) : StronglyMeasurable[m] f := by
  have hf : f = fun _ => f () := by
    funext u
    cases u
    rfl
  rw [hf]
  exact stronglyMeasurable_const

private theorem sa_t_centered_zero {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure[m0] Ω} {m : MeasurableSpace Ω} {B : Ω → ℝ}
    (hB : ∀ ω, B ω = 0) : IsCenteredNoise m μ (fun _ => 0) B := by
  refine ⟨?_, ?_⟩
  · have h0 : (fun _ : Ω => ENNReal.ofReal ((0 : ℝ) ^ 2)) = 0 := by
      funext ω
      simp
    have hB0 : (fun ω : Ω => ENNReal.ofReal (B ω)) = 0 := by
      funext ω
      simp [hB ω]
    rw [h0, hB0, condLExp_zero]
  · have hpos : (fun _ : Ω => ENNReal.ofReal (0 : ℝ)) = 0 := by
      funext ω
      simp
    have hneg : (fun _ : Ω => ENNReal.ofReal (-(0 : ℝ))) = 0 := by
      funext ω
      simp
    rw [hpos, hneg, condLExp_zero]

/-- The halving map toward `1`. -/
noncomputable def halveMap : (Unit → ℝ) → Unit → ℝ := fun y i => (y i + 1) / 2

/-- Its asynchronous iterate from `0` with harmonic steps, zero noise and no delays. -/
noncomputable def halveIterate : ℕ → Unit → Unit → ℝ
  | 0, _, _ => 0
  | t + 1, ω, i =>
      halveIterate t ω i +
        harmonicStep i t ω * ((halveIterate t ω i + 1) / 2 - halveIterate t ω i)

private theorem ct_t_wmn_unit (z : Unit → ℝ) :
    weightedMaxNorm unitWeight z = |z ()| := by
  simp only [weightedMaxNorm, unitWeight, div_one]
  exact ciSup_unique

private theorem ct_t_halving (y : Unit → ℝ) :
    weightedMaxNorm unitWeight (halveMap y - fun _ => 1) ≤
      1 / 2 * weightedMaxNorm unitWeight (y - fun _ => 1) := by
  rw [ct_t_wmn_unit, ct_t_wmn_unit]
  simp only [halveMap, Pi.sub_apply]
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hpt : ∀ a : ℝ, |(a + 1) / 2 - 1| = |a - 1| / 2 := by
    intro a
    rw [show (a + 1) / 2 - 1 = (a - 1) / 2 by ring, abs_div, abs_of_pos h2]
  rw [hpt]
  linarith

/-- **Positive control.** Theorem 3 applies to the halving map: the iterates converge to `1`
almost surely (here, surely). -/
theorem tC1_tendsto :
    ∀ᵐ ω ∂(Measure.dirac ()), Tendsto (fun t => halveIterate t ω) atTop (𝓝 (fun _ => 1)) := by
  have hx : IsAsyncIteration halveMap harmonicStep (fun _ _ _ => 0)
      (fun _ _ t _ => t) halveIterate := by
    intro t ω i
    simp only [halveIterate, delayedState, halveMap]
    rw [add_zero]
  have hτ_le : ∀ (i j : Unit) (t : ℕ) (ω : Unit),
      (fun _ _ t _ => t : Unit → Unit → ℕ → Unit → ℕ) i j t ω ≤ t :=
    fun i j t ω => le_refl t
  have hτ_lim : ∀ᵐ ω ∂(Measure.dirac ()), ∀ (i j : Unit),
      Tendsto (fun t => (fun _ _ t _ => t : Unit → Unit → ℕ → Unit → ℕ) i j t ω)
        atTop atTop :=
    Filter.Eventually.of_forall fun ω i j => tendsto_id
  have hx0 : StronglyMeasurable[unitFiltration 0] (halveIterate 0) :=
    stronglyMeasurable_unit _
  have hw_meas : ∀ (i : Unit) (t : ℕ),
      StronglyMeasurable[unitFiltration (t + 1)]
        ((fun _ _ _ => 0 : Unit → ℕ → Unit → ℝ) i t) :=
    fun i t => stronglyMeasurable_unit _
  have hα_adapted : ∀ i : Unit, StronglyAdapted unitFiltration (harmonicStep i) :=
    fun i t => stronglyMeasurable_unit _
  have hτ_meas : ∀ (i j : Unit) (t : ℕ),
      Measurable[unitFiltration t]
        ((fun _ _ t _ => t : Unit → Unit → ℕ → Unit → ℕ) i j t) :=
    fun i j t => measurable_const
  have hF_meas : Measurable halveMap := by
    unfold halveMap
    exact Measurable.of_eval fun i =>
      ((measurable_pi_apply i).add measurable_const).div_const _
  have hw : ∀ (i : Unit) (t : ℕ),
      IsCenteredNoise (unitFiltration t) (Measure.dirac ())
        ((fun _ _ _ => 0 : Unit → ℕ → Unit → ℝ) i t)
        (fun ω => 0 + 0 * runMax (fun _ => 1) (fun s => halveIterate s ω) t ^ 2) := by
    intro i t
    apply sa_t_centered_zero
    intro ω
    simp
  have hα01 : ∀ᵐ ω ∂(Measure.dirac ()), ∀ (i : Unit) (t : ℕ),
      harmonicStep i t ω ∈ Set.Icc (0 : ℝ) 1 :=
    Filter.Eventually.of_forall fun ω i t => harmonicStep_mem i t ω
  have hα_div : ∀ᵐ ω ∂(Measure.dirac ()), ∀ i : Unit,
      Tendsto (fun n => ∑ t ∈ Finset.range n, harmonicStep i t ω) atTop atTop :=
    Filter.Eventually.of_forall fun ω i => harmonicStep_tendsto i ω
  have hα_sq : ∀ᵐ ω ∂(Measure.dirac ()), ∀ (i : Unit) (n : ℕ),
      ∑ t ∈ Finset.range n, harmonicStep i t ω ^ 2 ≤ 2 :=
    Filter.Eventually.of_forall fun ω i n => harmonicStep_sq_le i ω n
  exact ae_tendsto_of_contraction hx hτ_le hτ_lim hx0 hw_meas hα_adapted hτ_meas
    hF_meas hw hα01 hα_div hα_sq (fun i => one_pos : ∀ i, 0 < unitWeight i)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 : ℝ) / 2 < 1 by norm_num)
    ct_t_halving

/-- **Assumption 5 for the halving map** with `xstar = 1`, `β = 1 / 2` and unit weights. -/
theorem tC2_assumption5_halving (y : Unit → ℝ) :
    weightedMaxNorm unitWeight (halveMap y - fun _ => 1) ≤
      1 / 2 * weightedMaxNorm unitWeight (y - fun _ => 1) := by
  exact ct_t_halving y

/-- **Uniqueness on the halving map:** every fixed point is `1`. -/
theorem tC3_unique {y : Unit → ℝ} (hy : halveMap y = y) : y = fun _ => 1 := by
  exact eq_of_apply_eq_of_contraction (v := unitWeight) (β := 1 / 2)
    (fun i => one_pos : ∀ i, 0 < unitWeight i)
    (show (1 : ℝ) / 2 < 1 by norm_num) tC2_assumption5_halving hy

/-- The stuck iterate of `F y = y / 2` from `x 0 = 1` when every read is the initial state. -/
noncomputable def stuckIterate : ℕ → Unit → Unit → ℝ := fun t _ _ => if t = 0 then 1 else 1 / 2

/-- **Assumption 1 is necessary.** With every delayed index `0`, the halving-toward-`0` map,
zero noise and harmonic steps meet the update, the delay bound, the measurability, noise and
step hypotheses of Theorem 3 and Assumption 5 (with `xstar = 0`, `β = 1 / 2`, unit weights,
`A = B = 0`, `C = 2`), the delayed indices do not tend to infinity, and the iterates do not
converge to `0`. -/
theorem contraction_needs_delay_limit :
    IsAsyncIteration (fun y i => y i / 2) (harmonicStep (ι := Unit) (Ω := Unit))
        (fun _ _ _ => 0) (fun _ _ _ _ => 0) stuckIterate ∧
      (∀ i j t ω, (fun _ _ _ _ => 0 : Unit → Unit → ℕ → Unit → ℕ) i j t ω ≤ t) ∧
      StronglyMeasurable[unitFiltration 0] (stuckIterate 0) ∧
      (∀ (i : Unit) (t : ℕ), StronglyMeasurable[unitFiltration (t + 1)]
        ((fun _ _ _ => 0 : Unit → ℕ → Unit → ℝ) i t)) ∧
      (∀ i : Unit, StronglyAdapted unitFiltration (harmonicStep i)) ∧
      (∀ (i j : Unit) (t : ℕ), Measurable[unitFiltration t]
        ((fun _ _ _ _ => 0 : Unit → Unit → ℕ → Unit → ℕ) i j t)) ∧
      Measurable (fun y i => y i / 2 : (Unit → ℝ) → Unit → ℝ) ∧
      (∀ (i : Unit) (t : ℕ), IsCenteredNoise (unitFiltration t) (Measure.dirac ())
        ((fun _ _ _ => 0 : Unit → ℕ → Unit → ℝ) i t)
        fun ω => 0 + 0 * runMax (fun _ => 1) (fun s => stuckIterate s ω) t ^ 2) ∧
      (∀ᵐ ω ∂(Measure.dirac ()), ∀ (i : Unit) t, harmonicStep i t ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂(Measure.dirac ()), ∀ (i : Unit),
        Tendsto (fun n => ∑ t ∈ Finset.range n, harmonicStep i t ω) atTop atTop) ∧
      (∀ᵐ ω ∂(Measure.dirac ()), ∀ (i : Unit) n, ∑ t ∈ Finset.range n, harmonicStep i t ω ^ 2 ≤ 2) ∧
      (∀ y, weightedMaxNorm unitWeight ((fun y i => y i / 2) y - 0) ≤
        1 / 2 * weightedMaxNorm unitWeight (y - 0)) ∧
      ¬ (∀ᵐ ω ∂(Measure.dirac ()), ∀ (i j : Unit),
        Tendsto (fun t => (fun _ _ _ _ => 0 : Unit → Unit → ℕ → Unit → ℕ) i j t ω) atTop atTop) ∧
      ¬ (∀ᵐ ω ∂(Measure.dirac ()), Tendsto (fun t => stuckIterate t ω) atTop (𝓝 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ω i
    have h0 : stuckIterate 0 ω i = 1 := by simp [stuckIterate]
    have hF : (fun y i => y i / 2 : (Unit → ℝ) → Unit → ℝ)
        (delayedState stuckIterate (fun _ _ _ _ => 0) i t ω) i = 1 / 2 := by
      simp only [delayedState]
      rw [h0]
    have hnoise : (fun _ _ _ => 0 : Unit → ℕ → Unit → ℝ) i t ω = 0 := rfl
    cases t with
    | zero =>
      have hne : (0 : ℕ) + 1 ≠ 0 := Nat.add_one_ne_zero 0
      have hz1 : stuckIterate (0 + 1) ω i = 1 / 2 := by simp [stuckIterate, hne]
      have hα : harmonicStep i 0 ω = 1 := by simp [harmonicStep]
      rw [hF, h0, hz1, hα, hnoise]
      norm_num
    | succ n =>
      have hs1 : stuckIterate (n + 1) ω i = 1 / 2 := by simp [stuckIterate]
      have hs2 : stuckIterate (n + 1 + 1) ω i = 1 / 2 := by simp [stuckIterate]
      rw [hF, hs1, hs2, hnoise]
      norm_num
  · exact fun i j t ω => Nat.zero_le t
  · exact stronglyMeasurable_unit _
  · exact fun i t => stronglyMeasurable_unit _
  · exact fun i t => stronglyMeasurable_unit _
  · exact fun i j t => measurable_const
  · exact Measurable.of_eval fun i => (measurable_pi_apply i).div_const _
  · intro i t
    apply sa_t_centered_zero
    intro ω
    simp
  · exact Filter.Eventually.of_forall fun ω i t => harmonicStep_mem i t ω
  · exact Filter.Eventually.of_forall fun ω i => harmonicStep_tendsto i ω
  · exact Filter.Eventually.of_forall fun ω i n => harmonicStep_sq_le i ω n
  · intro y
    rw [ct_t_wmn_unit, ct_t_wmn_unit]
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero]
    have h2 : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
    rw [abs_div, h2]
    linarith
  · rw [MeasureTheory.ae_dirac_eq, Filter.eventually_pure]
    intro h
    have h00 := h () ()
    have hev := (Filter.tendsto_atTop.mp h00) 1
    obtain ⟨t, ht⟩ := hev.exists
    dsimp only at ht
    norm_num at ht
  · rw [MeasureTheory.ae_dirac_eq, Filter.eventually_pure]
    intro h
    have heq : (fun t => stuckIterate t ()) =ᶠ[atTop]
        (fun _ => fun _ : Unit => (1 / 2 : ℝ)) := by
      filter_upwards [Filter.eventually_gt_atTop 0] with t ht
      show stuckIterate t () = fun _ : Unit => (1 / 2 : ℝ)
      funext i
      have ht0 : t ≠ 0 := ne_of_gt ht
      simp [stuckIterate, ht0]
    have hlim : Tendsto (fun t => stuckIterate t ()) atTop
        (𝓝 (fun _ : Unit => (1 / 2 : ℝ))) :=
      Tendsto.congr' heq.symm tendsto_const_nhds
    have hcon := tendsto_nhds_unique h hlim
    have h01 := congrFun hcon ()
    simp only [Pi.zero_apply] at h01
    norm_num at h01

/-- **`β < 1` is necessary.** The identity map meets Assumption 5 with `β = 1` and `xstar = 0`,
the constant iterate `1` follows the update with no delays, and it does not converge to `0`. -/
theorem contraction_needs_beta_lt_one :
    IsAsyncIteration (fun y => y) (harmonicStep (ι := Unit) (Ω := Unit))
        (fun _ _ _ => 0) (fun _ _ t _ => t) (fun _ _ _ => 1) ∧
      (∀ y, weightedMaxNorm unitWeight ((fun y => y) y - 0) ≤
        1 * weightedMaxNorm unitWeight (y - 0)) ∧
      ¬ (∀ᵐ ω ∂(Measure.dirac ()),
        Tendsto (fun t => (fun _ _ _ => 1 : ℕ → Unit → Unit → ℝ) t ω) atTop (𝓝 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ω i
    simp only [delayedState]
    norm_num
  · intro y
    simp only [one_mul]
    exact le_refl _
  · rw [MeasureTheory.ae_dirac_eq, Filter.eventually_pure]
    intro h
    have h2 : Tendsto (fun _ : ℕ => (fun _ : Unit => (1 : ℝ))) atTop
        (𝓝 (fun _ : Unit => (1 : ℝ))) := tendsto_const_nhds
    have hcon := tendsto_nhds_unique h h2
    have h01 := congrFun hcon ()
    simp only [Pi.zero_apply] at h01
    norm_num at h01

/-- **Three factors of the shifting product** at `t₀ = 1` for the harmonic steps. -/
theorem tX3_prod_three :
    ∏ s ∈ Finset.range 3, (1 - (1 : ℝ) / ((1 + s : ℕ) + 1)) = 1 / 4 := by
  norm_num [Finset.prod_range_succ]

open Cslib.Algorithms.Lean.MarkovDecision

/-- **Q-learning consumer fit.** Theorem 3 instantiated at the Q-form operator: under its
hypotheses with `F = qBellman M γ`, unit weights and the Q-form Assumption 5 bound, the
iterates converge almost surely to `optimalQ`. -/
theorem tC6_qlearning_consumer {Ω S A : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} [Fintype S] [Fintype A] [Nonempty A]
    {M : MDP S A ℝ} {γ : ℝ} {α w : S × A → ℕ → Ω → ℝ} {τ : S × A → S × A → ℕ → Ω → ℕ}
    {x : ℕ → Ω → S × A → ℝ} {Ae Be Ce : ℝ}
    (hx : IsAsyncIteration (qBellman M γ : (S × A → ℝ) → S × A → ℝ) α w τ x) (hτ_le : ∀ i j t ω, τ i j t ω ≤ t)
    (hτ_lim : ∀ᵐ ω ∂μ, ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i)) (hτ_meas : ∀ i j t, Measurable[ℱ t] (τ i j t))
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => Ae + Be * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ Ce) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => x t ω) atTop (𝓝 (optimalQ M γ hM hγ0 hγ1)) := by
  exact ae_tendsto_of_contraction hx hτ_le hτ_lim hx0 hw_meas hα_adapted hτ_meas
    (measurable_qBellman M γ) hw hα01 hα_div hα_sq (fun _ => one_pos)
    hγ0 hγ1 (weightedMaxNorm_qBellman_sub_optimalQ_le hM hγ0 hγ1)

#print axioms apply_eq_of_contraction
#print axioms eq_of_apply_eq_of_contraction
#print axioms weightedMaxNorm_apply_le_of_contraction
#print axioms tendsto_prod_one_sub_of_tendsto_sum
#print axioms abs_sub_sub_restart_le
#print axioms box_shrink
#print axioms tendsto_of_contraction_of_restart_tail
#print axioms ae_uniform_tail_restart_of_bounded
#print axioms ae_tendsto_of_contraction

end Cslib.MachineLearning.ContractionTests
