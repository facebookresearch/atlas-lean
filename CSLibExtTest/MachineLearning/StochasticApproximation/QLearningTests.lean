/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.StochasticApproximation.QLearning
public import CSLibExtTest.MachineLearning.StochasticApproximation.ContractionTests

/-!
# Tests for the convergence of tabular Q-learning and TD(0)

* `tQ1_tendsto`: Q-learning on a one-pair model with harmonic steps, zero noise and no delays
  converges to `optimalQ`, the constant `2`;
* `tQ2_updateTimes`: the same pair updated at the even times only, through the update-time form;
* `tT1_tendsto`, `tT2_updateTimes`: TD(0) on the one-state model, in both forms, limit `2`;
* `tL1_frequently`: harmonic steps are positive infinitely often;
* `qlearning_needs_updates`, `td0_needs_updates`: a pair or a state that is never updated meets
  every other hypothesis and does not converge.
-/

@[expose] public section

namespace Cslib.MachineLearning.QLearningTests

open MeasureTheory Filter Topology
open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging
open Cslib.MachineLearning.StochasticApproximation.ScaledIterate
open Cslib.MachineLearning.StochasticApproximation.QLearning
open Cslib.Algorithms.Lean.MarkovDecision
open Cslib.MachineLearning.ContractionTests

/-! ### One-state model -/

/-- One state and one action, reward `1`, staying put with probability `1`. -/
def oneMDP : MDP Unit Unit ℝ := ⟨fun _ _ => 1, fun _ _ _ => 1⟩

theorem oneMDP_stochastic : oneMDP.Stochastic := by
  unfold MDP.Stochastic oneMDP
  refine ⟨fun s a s' => zero_le_one, fun s a => ?_⟩
  change ∑ _ : Unit, (1 : ℝ) = 1
  simp

/-- With discount `1 / 2` the optimal action value is `2`. -/
theorem optimalQ_oneMDP :
    optimalQ oneMDP (1 / 2) oneMDP_stochastic (by norm_num) (by norm_num) = fun _ => 2 := by
  have h : qBellman oneMDP (1 / 2) (fun _ => 2) = fun _ => 2 := by
    funext p
    obtain ⟨s, a⟩ := p
    unfold qBellman qValue qMax
    simp only [Finset.sup'_const]
    change (1 : ℝ) + 1 / 2 * (∑ _ : Unit, (1 : ℝ) * 2) = 2
    simp only [Fintype.sum_unique]
    norm_num
  exact (eq_optimalQ_of_qBellman_eq oneMDP_stochastic _ _ h).symm

/-- With discount `1 / 2` the value of the only policy is `2`. -/
theorem policyValue_oneMDP :
    policyValue oneMDP (1 / 2) oneMDP_stochastic (by norm_num) (by norm_num) (fun _ => ()) =
      fun _ => 2 := by
  have h : policyBellman oneMDP (1 / 2) (fun _ => ()) (fun _ => 2) = fun _ => 2 := by
    funext s
    unfold policyBellman qValue
    change (1 : ℝ) + 1 / 2 * (∑ _ : Unit, (1 : ℝ) * 2) = 2
    simp only [Fintype.sum_unique]
    norm_num
  exact (eq_policyValue_of_policyBellman_eq oneMDP_stochastic _ _ (fun _ => ()) h).symm

/-- No delays: every read is current. -/
def noDelay {ι : Type*} : ι → ι → ℕ → Unit → ℕ := fun _ _ t _ => t

/-- The zero process, used as steps and as noise. -/
def zeroProc {ι : Type*} : ι → ℕ → Unit → ℝ := fun _ _ _ => 0

/-- The zero iterate. -/
def zeroIter {ι : Type*} : ℕ → Unit → ι → ℝ := fun _ _ _ => 0

/-- Steps `1 / (k + 1)` at the even times `2 k`, and `0` at the odd times. -/
noncomputable def evenStep {ι : Type*} : ι → ℕ → Unit → ℝ :=
  fun _ t _ => if t % 2 = 0 then 1 / (((t / 2 : ℕ) : ℝ) + 1) else 0

/-- The asynchronous iterate of `y ↦ 1 + y / 2` from `0` with steps `α`, zero noise and no
delays. -/
noncomputable def oneIterate {ι : Type*} (α : ι → ℕ → Unit → ℝ) : ℕ → Unit → ι → ℝ
  | 0, _, _ => 0
  | t + 1, ω, i =>
      oneIterate α t ω i + α i t ω * (1 + oneIterate α t ω i / 2 - oneIterate α t ω i)

/-! ### Positive controls -/

private theorem ql_tp_q_hx :
    ∀ α : Unit × Unit → ℕ → Unit → ℝ,
      IsAsyncIteration (qBellman oneMDP (1 / 2) : (Unit × Unit → ℝ) → Unit × Unit → ℝ)
        α zeroProc noDelay (oneIterate α) := by
  intro α t ω i
  rcases i with ⟨⟨⟩, ⟨⟩⟩
  simp only [oneIterate, delayedState, noDelay, zeroProc, qBellman, qValue, qMax,
    oneMDP]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sup'_singleton,
    Finset.sum_singleton, one_mul, add_zero]
  ring

/-- **Q-learning, positive control.** On `oneMDP` with discount `1 / 2`, harmonic steps, zero
noise and no delays, the Q-learning iterates converge to `optimalQ`, the constant `2`. -/
theorem tQ1_tendsto :
    ∀ᵐ ω ∂(Measure.dirac ()),
      Tendsto (fun t => oneIterate (ι := Unit × Unit) harmonicStep t ω) atTop
        (𝓝 (fun _ => 2)) := by
  have h :=
    ae_tendsto_optimalQ (μ := Measure.dirac ()) (ℱ := unitFiltration) (M := oneMDP)
      (γ := 1 / 2) (α := harmonicStep) (w := zeroProc) (τ := noDelay)
      (x := oneIterate harmonicStep) (Ae := 0) (Be := 0) (Ce := 2)
      (ql_tp_q_hx harmonicStep) (fun _ _ _ _ => le_rfl)
      (MeasureTheory.ae_of_all _ fun _ _ _ => Filter.tendsto_id)
      (stronglyMeasurable_unit _) (fun _ _ => stronglyMeasurable_unit _)
      (fun _ _ => stronglyMeasurable_unit _) (fun _ _ _ => measurable_const)
      oneMDP_stochastic (by norm_num) (by norm_num)
      (fun _ _ => sa_t_centered_zero fun _ => by simp)
      (MeasureTheory.ae_of_all _ fun ω i t => harmonicStep_mem i t ω)
      (MeasureTheory.ae_of_all _ fun ω i => harmonicStep_tendsto i ω)
      (MeasureTheory.ae_of_all _ fun ω i n => harmonicStep_sq_le i ω n)
  rw [optimalQ_oneMDP] at h
  exact h

private theorem ql_tp_even_transport {ι : Type*} (i : ι) (k : ℕ) (ω : Unit) :
    evenStep i (2 * k) ω = harmonicStep i k ω := by
  unfold evenStep harmonicStep
  simp only [Nat.mul_mod_right, Nat.mul_div_cancel_left k two_pos, ite_true]

private theorem ql_tp_even_strict : StrictMono (fun k => 2 * k) := by
  intro a b h
  dsimp only
  omega

private theorem ql_tp_even_mem {ι : Type*} (i : ι) (t : ℕ) (ω : Unit) :
    evenStep i t ω ∈ Set.Icc (0 : ℝ) 1 := by
  unfold evenStep
  split_ifs
  · exact harmonicStep_mem i (t / 2) ω
  · exact Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩

private theorem ql_tp_even_off {ι : Type*} (i : ι) (t : ℕ) (ω : Unit) :
    t ∉ Set.range (fun k => 2 * k) → evenStep i t ω = 0 := by
  intro hnot
  unfold evenStep
  split_ifs with h
  · exfalso
    apply hnot
    exact ⟨t / 2, by dsimp only; omega⟩
  · rfl

/-- **Q-learning with explicit update times, positive control.** The pair of `oneMDP` is
updated at the even times `2 k` only, with step `1 / (k + 1)` at its `k`-th update; the
update-time form applies and the iterates converge to `2`. -/
theorem tQ2_updateTimes :
    ∀ᵐ ω ∂(Measure.dirac ()),
      Tendsto (fun t => oneIterate (ι := Unit × Unit) evenStep t ω) atTop
        (𝓝 (fun _ => 2)) := by
  have h :=
    ae_tendsto_optimalQ_of_updateTimes (μ := Measure.dirac ()) (ℱ := unitFiltration)
      (M := oneMDP) (γ := 1 / 2) (α := evenStep) (w := zeroProc) (τ := noDelay)
      (x := oneIterate evenStep) (n := fun _ k _ => 2 * k) (Ae := 0) (Be := 0)
      (Ce := 2) (ql_tp_q_hx evenStep) (fun _ _ _ _ => le_rfl)
      (MeasureTheory.ae_of_all _ fun _ _ _ => Filter.tendsto_id)
      (stronglyMeasurable_unit _) (fun _ _ => stronglyMeasurable_unit _)
      (fun _ _ => stronglyMeasurable_unit _) (fun _ _ _ => measurable_const)
      oneMDP_stochastic (by norm_num) (by norm_num)
      (fun _ _ => sa_t_centered_zero fun _ => by simp)
      (MeasureTheory.ae_of_all _ fun ω i t => ql_tp_even_mem i t ω)
      (MeasureTheory.ae_of_all _ fun _ _ => ql_tp_even_strict)
      (MeasureTheory.ae_of_all _ fun ω i t ht => ql_tp_even_off i t ω ht)
      (MeasureTheory.ae_of_all _ fun ω i =>
        Filter.Tendsto.congr (fun K => Finset.sum_congr rfl fun k _ =>
          (ql_tp_even_transport i k ω).symm) (harmonicStep_tendsto i ω))
      (MeasureTheory.ae_of_all _ fun ω i K => le_trans
        (le_of_eq (Finset.sum_congr rfl fun k _ =>
          congrArg (· ^ 2) (ql_tp_even_transport i k ω)))
        (harmonicStep_sq_le i ω K))
  rw [optimalQ_oneMDP] at h
  exact h

private theorem ql_tp_t_hx :
    ∀ α : Unit → ℕ → Unit → ℝ,
      IsAsyncIteration (policyBellman oneMDP (1 / 2) (fun _ => ())) α zeroProc
        noDelay (oneIterate α) := by
  intro α t ω i
  rcases i with ⟨⟩
  simp only [oneIterate, delayedState, noDelay, zeroProc, policyBellman, qValue,
    oneMDP]
  simp only [Fintype.sum_unique, PUnit.default_eq_unit, one_mul, add_zero]
  ring

/-- **TD(0), positive control.** The same model as policy evaluation of its only policy: the
iterates converge to `policyValue`, the constant `2`. -/
theorem tT1_tendsto :
    ∀ᵐ ω ∂(Measure.dirac ()),
      Tendsto (fun t => oneIterate (ι := Unit) harmonicStep t ω) atTop (𝓝 (fun _ => 2)) := by
  have h :=
    ae_tendsto_policyValue (μ := Measure.dirac ()) (ℱ := unitFiltration) (M := oneMDP)
      (γ := 1 / 2) (π := fun _ => ()) (α := harmonicStep) (w := zeroProc)
      (τ := noDelay) (x := oneIterate harmonicStep) (Ae := 0) (Be := 0) (Ce := 2)
      (ql_tp_t_hx harmonicStep) (fun _ _ _ _ => le_rfl)
      (MeasureTheory.ae_of_all _ fun _ _ _ => Filter.tendsto_id)
      (stronglyMeasurable_unit _) (fun _ _ => stronglyMeasurable_unit _)
      (fun _ _ => stronglyMeasurable_unit _) (fun _ _ _ => measurable_const)
      oneMDP_stochastic (by norm_num) (by norm_num)
      (fun _ _ => sa_t_centered_zero fun _ => by simp)
      (MeasureTheory.ae_of_all _ fun ω i t => harmonicStep_mem i t ω)
      (MeasureTheory.ae_of_all _ fun ω i => harmonicStep_tendsto i ω)
      (MeasureTheory.ae_of_all _ fun ω i n => harmonicStep_sq_le i ω n)
  rw [policyValue_oneMDP] at h
  exact h

/-- **TD(0) with explicit update times, positive control.** The state is updated at the even
times only; the update-time form applies and the iterates converge to `2`. -/
theorem tT2_updateTimes :
    ∀ᵐ ω ∂(Measure.dirac ()),
      Tendsto (fun t => oneIterate (ι := Unit) evenStep t ω) atTop (𝓝 (fun _ => 2)) := by
  have h :=
    ae_tendsto_policyValue_of_updateTimes (μ := Measure.dirac ()) (ℱ := unitFiltration)
      (M := oneMDP) (γ := 1 / 2) (π := fun _ => ()) (α := evenStep) (w := zeroProc)
      (τ := noDelay) (x := oneIterate evenStep) (n := fun _ k _ => 2 * k) (Ae := 0)
      (Be := 0) (Ce := 2) (ql_tp_t_hx evenStep) (fun _ _ _ _ => le_rfl)
      (MeasureTheory.ae_of_all _ fun _ _ _ => Filter.tendsto_id)
      (stronglyMeasurable_unit _) (fun _ _ => stronglyMeasurable_unit _)
      (fun _ _ => stronglyMeasurable_unit _) (fun _ _ _ => measurable_const)
      oneMDP_stochastic (by norm_num) (by norm_num)
      (fun _ _ => sa_t_centered_zero fun _ => by simp)
      (MeasureTheory.ae_of_all _ fun ω i t => ql_tp_even_mem i t ω)
      (MeasureTheory.ae_of_all _ fun _ _ => ql_tp_even_strict)
      (MeasureTheory.ae_of_all _ fun ω i t ht => ql_tp_even_off i t ω ht)
      (MeasureTheory.ae_of_all _ fun ω i =>
        Filter.Tendsto.congr (fun K => Finset.sum_congr rfl fun k _ =>
          (ql_tp_even_transport i k ω).symm) (harmonicStep_tendsto i ω))
      (MeasureTheory.ae_of_all _ fun ω i K => le_trans
        (le_of_eq (Finset.sum_congr rfl fun k _ =>
          congrArg (· ^ 2) (ql_tp_even_transport i k ω)))
        (harmonicStep_sq_le i ω K))
  rw [policyValue_oneMDP] at h
  exact h

/-- **Harmonic steps update infinitely often.** -/
theorem tL1_frequently : ∃ᶠ t in atTop, 0 < harmonicStep () t () := by
  exact MetaMathlibExt.frequently_pos_of_tendsto_sum (harmonicStep_tendsto () ())

/-! ### Updates are necessary -/

/-- **Updates are necessary for Q-learning.** On `oneMDP` with discount `1 / 2`, the iterate
with all steps `0`, zero noise and no delays meets the update rule, the delay, measurability
and noise hypotheses of `ae_tendsto_optimalQ` (with `Ae = Be = 0`), the step range and the
squared-step bound with `Ce = 0`; its step sums do not diverge, its pair is never updated, and
it does not converge to `optimalQ`. -/
theorem qlearning_needs_updates :
    IsAsyncIteration (qBellman oneMDP (1 / 2) : (Unit × Unit → ℝ) → Unit × Unit → ℝ)
        zeroProc zeroProc noDelay zeroIter ∧
      (∀ i j t ω, noDelay (ι := Unit × Unit) i j t ω ≤ t) ∧
      (∀ᵐ ω ∂(Measure.dirac ()), ∀ i j : Unit × Unit,
        Tendsto (fun t => noDelay i j t ω) atTop atTop) ∧
      StronglyMeasurable[unitFiltration 0] (zeroIter (ι := Unit × Unit) 0) ∧
      (∀ (i : Unit × Unit) t, StronglyMeasurable[unitFiltration (t + 1)] (zeroProc i t)) ∧
      (∀ i : Unit × Unit, StronglyAdapted unitFiltration (zeroProc i)) ∧
      (∀ (i j : Unit × Unit) t, Measurable[unitFiltration t] (noDelay i j t)) ∧
      (∀ (i : Unit × Unit) t, IsCenteredNoise (unitFiltration t) (Measure.dirac ()) (zeroProc i t)
        fun ω => 0 + 0 * runMax (fun _ => 1) (fun s => zeroIter (ι := Unit × Unit) s ω) t ^ 2) ∧
      (∀ᵐ ω ∂(Measure.dirac ()), ∀ (i : Unit × Unit) t, zeroProc i t ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂(Measure.dirac ()), ∀ (i : Unit × Unit) n,
        ∑ t ∈ Finset.range n, zeroProc i t ω ^ 2 ≤ 0) ∧
      ¬ (∀ᵐ ω ∂(Measure.dirac ()), ∀ i : Unit × Unit,
        Tendsto (fun n => ∑ t ∈ Finset.range n, zeroProc i t ω) atTop atTop) ∧
      (∀ (i : Unit × Unit) ω, ¬ ∃ᶠ t in atTop, 0 < zeroProc i t ω) ∧
      ¬ (∀ᵐ ω ∂(Measure.dirac ()), Tendsto (fun t => zeroIter (ι := Unit × Unit) t ω) atTop
        (𝓝 (optimalQ oneMDP (1 / 2) oneMDP_stochastic (by norm_num) (by norm_num)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ω i
    simp [zeroIter, zeroProc]
  · exact fun _ _ _ _ => le_rfl
  · exact MeasureTheory.ae_of_all _ fun _ _ _ => Filter.tendsto_id
  · exact stronglyMeasurable_unit _
  · exact fun _ _ => stronglyMeasurable_unit _
  · exact fun _ _ => stronglyMeasurable_unit _
  · exact fun _ _ _ => measurable_const
  · intro i t
    apply sa_t_centered_zero
    intro ω
    simp
  · exact MeasureTheory.ae_of_all _ fun _ _ _ => Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩
  · exact MeasureTheory.ae_of_all _ fun _ _ _ => by simp [zeroProc]
  · rw [MeasureTheory.ae_dirac_eq, Filter.eventually_pure]
    intro h
    simp only [zeroProc, Finset.sum_const_zero] at h
    exact Filter.not_tendsto_const_atTop 0 atTop (h ((), ()))
  · exact fun _ _ => by simp [zeroProc]
  · rw [optimalQ_oneMDP, MeasureTheory.ae_dirac_eq, Filter.eventually_pure]
    intro h
    unfold zeroIter at h
    have h2 := tendsto_const_nhds_iff.mp h
    have h3 := congrFun h2 ((), ())
    norm_num at h3

/-- **Updates are necessary for TD(0).** The one-state model as policy evaluation, with all
steps `0`, zero noise and no delays, meets every hypothesis of `ae_tendsto_policyValue` except
the divergence of the step sums (with `Ae = Be = Ce = 0`); its state is never updated, and it
does not converge to `policyValue`. -/
theorem td0_needs_updates :
    IsAsyncIteration (policyBellman oneMDP (1 / 2) (fun _ => ())) zeroProc zeroProc noDelay
        zeroIter ∧
      (∀ i j t ω, noDelay (ι := Unit) i j t ω ≤ t) ∧
      (∀ᵐ ω ∂(Measure.dirac ()), ∀ i j : Unit,
        Tendsto (fun t => noDelay i j t ω) atTop atTop) ∧
      StronglyMeasurable[unitFiltration 0] (zeroIter (ι := Unit) 0) ∧
      (∀ (i : Unit) t, StronglyMeasurable[unitFiltration (t + 1)] (zeroProc i t)) ∧
      (∀ i : Unit, StronglyAdapted unitFiltration (zeroProc i)) ∧
      (∀ (i j : Unit) t, Measurable[unitFiltration t] (noDelay i j t)) ∧
      (∀ (i : Unit) t, IsCenteredNoise (unitFiltration t) (Measure.dirac ()) (zeroProc i t)
        fun ω => 0 + 0 * runMax (fun _ => 1) (fun s => zeroIter (ι := Unit) s ω) t ^ 2) ∧
      (∀ᵐ ω ∂(Measure.dirac ()), ∀ (i : Unit) t, zeroProc i t ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂(Measure.dirac ()), ∀ (i : Unit) n,
        ∑ t ∈ Finset.range n, zeroProc i t ω ^ 2 ≤ 0) ∧
      ¬ (∀ᵐ ω ∂(Measure.dirac ()), ∀ i : Unit,
        Tendsto (fun n => ∑ t ∈ Finset.range n, zeroProc i t ω) atTop atTop) ∧
      (∀ (i : Unit) ω, ¬ ∃ᶠ t in atTop, 0 < zeroProc i t ω) ∧
      ¬ (∀ᵐ ω ∂(Measure.dirac ()), Tendsto (fun t => zeroIter (ι := Unit) t ω) atTop
        (𝓝 (policyValue oneMDP (1 / 2) oneMDP_stochastic (by norm_num) (by norm_num)
          (fun _ => ())))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ω i
    simp [zeroIter, zeroProc]
  · exact fun _ _ _ _ => le_rfl
  · exact MeasureTheory.ae_of_all _ fun _ _ _ => Filter.tendsto_id
  · exact stronglyMeasurable_unit _
  · exact fun _ _ => stronglyMeasurable_unit _
  · exact fun _ _ => stronglyMeasurable_unit _
  · exact fun _ _ _ => measurable_const
  · intro i t
    apply sa_t_centered_zero
    intro ω
    simp
  · exact MeasureTheory.ae_of_all _ fun _ _ _ => Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩
  · exact MeasureTheory.ae_of_all _ fun _ _ _ => by simp [zeroProc]
  · rw [MeasureTheory.ae_dirac_eq, Filter.eventually_pure]
    intro h
    simp only [zeroProc, Finset.sum_const_zero] at h
    exact Filter.not_tendsto_const_atTop 0 atTop (h ())
  · exact fun _ _ => by simp [zeroProc]
  · rw [policyValue_oneMDP, MeasureTheory.ae_dirac_eq, Filter.eventually_pure]
    intro h
    unfold zeroIter at h
    have h2 := tendsto_const_nhds_iff.mp h
    have h3 := congrFun h2 ()
    norm_num at h3

#print axioms weightedMaxNorm_policyBellman_sub_le
#print axioms weightedMaxNorm_policyBellman_sub_policyValue_le
#print axioms continuous_policyBellman
#print axioms MetaMathlibExt.frequently_pos_of_tendsto_sum
#print axioms ae_tendsto_optimalQ
#print axioms ae_tendsto_optimalQ_of_updateTimes
#print axioms ae_tendsto_policyValue
#print axioms ae_tendsto_policyValue_of_updateTimes

end Cslib.MachineLearning.QLearningTests
