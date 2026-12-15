/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionFrozenStep

/-! # Iterating a frozen-clock event step with a bound on the number of events -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal BigOperators

namespace ProbabilityTheory.ReactionFrozenStep

-- Physical time, the vector of operational readings, and the current state.
@[nolint docBlame] abbrev Configuration (ι E : Type*) := ℝ≥0 × (ι → ℝ≥0) × E

@[nolint docBlame] noncomputable def stepLength {ι E : Type*} (w : ι → ℝ≥0 → ℕ)
    (rate : ι → E → ℝ≥0) (T : ℝ≥0) (a : Configuration ι E) : ℝ≥0 :=
  delay w a.2.1 (fun i ↦ rate i a.2.2) (T - a.1)

@[nolint docBlame] noncomputable def advance {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    (w : ι → ℝ≥0 → ℕ) (rate : ι → E → ℝ≥0) (ζ : ι → E) (x₀ : E) (T : ℝ≥0)
    (a : Configuration ι E) : Configuration ι E :=
  let Δ := stepLength w rate T a
  let c (i : ι) := a.2.1 i + rate i a.2.2 * Δ
  (a.1 + Δ, c, x₀ + ∑ i, PoissonProcess.readAt (w i, c i) • ζ i)

lemma time_advance_le {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    (w : ι → ℝ≥0 → ℕ) (rate : ι → E → ℝ≥0) (ζ : ι → E) (x₀ : E) (T : ℝ≥0)
    (a : Configuration ι E) (ha : a.1 ≤ T) : (advance w rate ζ x₀ T a).1 ≤ T := by
  change a.1 + stepLength w rate T a ≤ T
  calc
    _ ≤ a.1 + (T - a.1) := add_le_add_right (delay_le_deadline _ _ _ _) _
    _ = T := add_tsub_cancel_of_le ha

lemma time_le_advance {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    (w : ι → ℝ≥0 → ℕ) (rate : ι → E → ℝ≥0) (ζ : ι → E) (x₀ : E) (T : ℝ≥0)
    (a : Configuration ι E) : a.1 ≤ (advance w rate ζ x₀ T a).1 :=
  le_add_of_nonneg_right zero_le

-- Count every firing, including events that leave the state unchanged.
@[nolint docBlame] def totalSeen {ι E : Type*} [Fintype ι] (w : ι → ℝ≥0 → ℕ)
    (a : Configuration ι E) : ℕ := ∑ i, w i (a.2.1 i)

lemma totalSeen_lt_advance_of_before {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    (w : ι → ℝ≥0 → ℕ) (rate : ι → E → ℝ≥0) (ζ : ι → E) (x₀ : E) (T : ℝ≥0)
    (a : Configuration ι E) (hm : ∀ i, Monotone (w i)) (hR : ∀ i, IsRightContinuous (w i))
    (ha : (advance w rate ζ x₀ T a).1 < T) :
    totalSeen w a < totalSeen w (advance w rate ζ x₀ T a) := by
  let Δ := stepLength w rate T a
  have ha' : a.1 + Δ < T := ha
  have h₀ : a.1 ≤ T := (time_le_advance w rate ζ x₀ T a).trans ha.le
  have hδ : Δ < T - a.1 := by
    by_contra! h
    have he := add_le_add_right h a.1
    rw [add_tsub_cancel_of_le h₀] at he
    exact ha'.not_ge he
  obtain ⟨i, hi⟩ := exists_count_rises_at_delay w hm hR a.2.1 (fun i ↦ rate i a.2.2) _ hδ
  apply Finset.sum_lt_sum
  · intro j _
    exact hm j (le_add_of_nonneg_right zero_le)
  · exact ⟨i, Finset.mem_univ _, hi⟩

-- Iterate the exact next-event calculation from the initial reading zero.
@[nolint docBlame] noncomputable def simulate {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    (w : ι → ℝ≥0 → ℕ) (rate : ι → E → ℝ≥0) (ζ : ι → E) (x₀ : E) (T : ℝ≥0) :
    ℕ → Configuration ι E
  | 0 => (0, 0, x₀)
  | n + 1 => advance w rate ζ x₀ T (simulate w rate ζ x₀ T n)

-- A simulation with bounded drivers reaches its deadline after finitely many steps. If each
-- driver is monotone, right-continuous, and bounded by a given number of events, the exact
-- next-event simulation reaches its physical deadline after at most one step more than the sum of
-- those bounds. Events that leave the state unchanged still count toward the bound.
--
-- Source: derived here because every step not yet at the deadline consumes a new count.
theorem simulate_reaches_deadline {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    (w : ι → ℝ≥0 → ℕ) (rate : ι → E → ℝ≥0) (ζ : ι → E) (x₀ : E) (T : ℝ≥0)
    (hm : ∀ i, Monotone (w i)) (hR : ∀ i, IsRightContinuous (w i))
    (q : ι → ℕ) (hcap : ∀ i v, w i v ≤ q i) :
    (simulate w rate ζ x₀ T ((∑ i, q i) + 1)).1 = T := by
  let f := simulate w rate ζ x₀ T
  have hf (n : ℕ) : (f n).1 ≤ T := by
    induction n with
    | zero => exact zero_le
    | succ n hn => exact time_advance_le w rate ζ x₀ T (f n) hn
  have hsteps (n : ℕ) (hn : (f n).1 < T) : n ≤ totalSeen w (f n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hprev : (f n).1 < T := (time_le_advance w rate ζ x₀ T (f n)).trans_lt hn
      have hnext := totalSeen_lt_advance_of_before w rate ζ x₀ T (f n) hm hR hn
      exact Nat.succ_le_iff.mpr ((ih hprev).trans_lt hnext)
  let n := (∑ i, q i) + 1
  refine le_antisymm (hf n) (le_of_not_gt fun hn ↦ ?_)
  have hmax : totalSeen w (f n) ≤ ∑ i, q i := Finset.sum_le_sum fun i _ ↦ hcap i _
  exact Nat.not_succ_le_self _ ((hsteps n hn).trans hmax)

lemma measurable_simulate {ι E Ω : Type*} [Fintype ι] [AddCommMonoid E] [Countable E]
    [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω]
    {W : Ω → ι → ℝ≥0 → ℕ} (hW : Measurable W) {I : Ω → E} (hI : Measurable I)
    (rate : ι → E → ℝ≥0) (ζ : ι → E) (T : ℝ≥0) (n : ℕ) :
    Measurable (fun ω ↦ simulate (W ω) rate ζ (I ω) T n) := by
  induction n with
  | zero => exact measurable_const.prodMk (measurable_const.prodMk hI)
  | succ n hn =>
    let a (ω : Ω) := simulate (W ω) rate ζ (I ω) T n
    have ht : Measurable (fun ω ↦ (a ω).1) := measurable_fst.comp hn
    have hc : Measurable (fun ω ↦ (a ω).2.1) := measurable_fst.comp (measurable_snd.comp hn)
    have hx : Measurable (fun ω ↦ (a ω).2.2) := measurable_snd.comp (measurable_snd.comp hn)
    have hr : Measurable (fun ω i ↦ rate i (a ω).2.2) :=
      Measurable.of_eval fun i ↦ (measurable_of_countable (rate i)).comp hx
    let Δ (ω : Ω) := stepLength (W ω) rate T (a ω)
    have hΔ : Measurable Δ := measurable_delay hW hc hr (measurable_const.sub ht)
    let c' (ω : Ω) (i : ι) := (a ω).2.1 i + rate i (a ω).2.2 * Δ ω
    have hc' (i : ι) : Measurable (fun ω ↦ c' ω i) :=
      ((measurable_pi_apply i).comp hc).add (((measurable_pi_apply i).comp hr).mul hΔ)
    let cuts (ω : Ω) (i : ι) := PoissonProcess.readAt (W ω i, c' ω i)
    have hm : Measurable cuts := Measurable.of_eval fun i ↦
      PoissonProcess.measurable_readAt.comp (((measurable_pi_apply i).comp hW).prodMk (hc' i))
    let update (data : E × (ι → ℕ)) := data.1 + ∑ i, data.2 i • ζ i
    have hu : Measurable update := measurable_of_countable _
    exact (ht.add hΔ).prodMk ((Measurable.of_eval hc').prodMk (hu.comp (hI.prodMk hm)))

-- Measurable final readings of the bounded-driver simulation. If the input count paths are
-- measurable in the evaluation σ-algebra and the initial state is measurable in a countable state
-- space, then the terminal configuration obtained by performing one more step than the sum of the
-- specified cut counts is measurable. In particular these computations are observable from those
-- count-path inputs and the initial state alone.
--
-- Source: derived here using measurable event updates and a countably valued iteration bound.
theorem measurable_simulate_at_cap {ι E Ω : Type*} [Fintype ι] [AddCommMonoid E] [Countable E]
    [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω]
    {W : Ω → ι → ℝ≥0 → ℕ} (hW : Measurable W) {I : Ω → E} (hI : Measurable I)
    (rate : ι → E → ℝ≥0) (ζ : ι → E) (T : ℝ≥0) (u : ι → ℝ≥0) :
    Measurable (fun ω ↦ simulate (W ω) rate ζ (I ω) T ((∑ i, W ω i (u i)) + 1)) := by
  let cut (ω : Ω) := (∑ i, W ω i (u i)) + 1
  have hc : Measurable cut :=
    (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply (u i)).comp
      ((measurable_pi_apply i).comp hW)).add measurable_const
  exact measurable_select_countable cut (fun n ω ↦ simulate (W ω) rate ζ (I ω) T n)
    (fun n ↦ hc (measurableSet_singleton n)) (measurable_simulate hW hI rate ζ T)

end ProbabilityTheory.ReactionFrozenStep
