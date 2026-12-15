/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionRectangleObservable

/-! # A measurable evaluator for non-explosive integer reaction paths -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal BigOperators

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted

open ProbabilityTheory PoissonStoppingLine ReactionFrozenStep

@[nolint docBlame] noncomputable def cappedConfiguration {ι : Type*} [Fintype ι] {d : ℕ}
    (r : ι → (Fin d → ℝ) → ℝ≥0) (ζ : ι → Fin d → ℤ) (T : ℝ≥0)
    (n : ℕ) (data : (Fin d → ℤ) × (ι → ℝ≥0 → ℕ)) : Configuration ι (Fin d → ℤ) :=
  simulate (fun i t ↦ data.2 i (min (n : ℝ≥0) t)) (fun i z ↦ r i (integerVector d z))
    ζ data.1 T ((∑ i, data.2 i (n : ℝ≥0)) + 1)

private lemma measurable_cappedConfiguration {ι : Type*} [Fintype ι] {d : ℕ}
    (r : ι → (Fin d → ℝ) → ℝ≥0) (ζ : ι → Fin d → ℤ) (T : ℝ≥0) (n : ℕ) :
    Measurable (cappedConfiguration r ζ T n) := by
  let W (data : (Fin d → ℤ) × (ι → ℝ≥0 → ℕ)) (i : ι) (t : ℝ≥0) :=
    data.2 i (min (n : ℝ≥0) t)
  have hW : Measurable W := Measurable.of_eval fun i ↦ Measurable.of_eval fun t ↦
    (measurable_pi_apply (min (n : ℝ≥0) t)).comp ((measurable_pi_apply i).comp measurable_snd)
  have he : cappedConfiguration r ζ T n = fun data ↦
      simulate (W data) (fun i z ↦ r i (integerVector d z)) ζ data.1 T
        ((∑ i, W data i (n : ℝ≥0)) + 1) := by
    funext data
    simp only [cappedConfiguration, W, min_self]
  rw [he]
  exact measurable_simulate_at_cap hW measurable_fst
    (fun i z ↦ r i (integerVector d z)) ζ T (fun _ ↦ (n : ℝ≥0))

@[nolint docBlame] noncomputable def fits {ι : Type*} [Fintype ι] {d : ℕ}
    (r : ι → (Fin d → ℝ) → ℝ≥0) (ζ : ι → Fin d → ℤ) (T : ℝ≥0)
    (data : (Fin d → ℤ) × (ι → ℝ≥0 → ℕ)) (n : ℕ) : Prop :=
  ∀ i, (cappedConfiguration r ζ T n data).2.1 i ≤ (n : ℝ≥0)

private lemma measurableSet_fits {ι : Type*} [Fintype ι] {d : ℕ}
    (r : ι → (Fin d → ℝ) → ℝ≥0) (ζ : ι → Fin d → ℤ) (T : ℝ≥0) (n : ℕ) :
    MeasurableSet {data | fits r ζ T data n} := by
  have he : {data | fits r ζ T data n} = ⋂ i,
      {data | (cappedConfiguration r ζ T n data).2.1 i ≤ (n : ℝ≥0)} := by
    ext; simp [fits]
  rw [he]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le
    ((measurable_pi_apply i).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_cappedConfiguration r ζ T n))))
    measurable_const

-- Evaluate the integer reaction state at a fixed time from the initial state and driver paths.
-- Choose the first finite operational cap that suffices, returning the initial state if none
-- does.
noncomputable def decodeReactionState {ι : Type*} [Fintype ι] {d : ℕ}
    (r : ι → (Fin d → ℝ) → ℝ≥0) (ζ : ι → Fin d → ℤ) (T : ℝ≥0)
    (data : (Fin d → ℤ) × (ι → ℝ≥0 → ℕ)) : Fin d → ℤ := by
  classical
  exact if h : ∃ n, fits r ζ T data n then
    (cappedConfiguration r ζ T (Nat.find h) data).2.2 else data.1

lemma measurable_decodeReactionState {ι : Type*} [Fintype ι] {d : ℕ}
    (r : ι → (Fin d → ℝ) → ℝ≥0) (ζ : ι → Fin d → ℤ) (T : ℝ≥0) :
    Measurable (decodeReactionState r ζ T) := by
  classical
  let Data := (Fin d → ℤ) × (ι → ℝ≥0 → ℕ)
  let cut (data : Data) : Option ℕ :=
    if h : ∃ n, fits r ζ T data n then some (Nat.find h) else none
  let V : Option ℕ → Data → Fin d → ℤ
    | none => Prod.fst
    | some n => fun data ↦ (cappedConfiguration r ζ T n data).2.2
  have hc (j : Option ℕ) : MeasurableSet {data | cut data = j} := by
    cases j with
    | none =>
      have he : {data | cut data = none} = (⋃ n, {data | fits r ζ T data n})ᶜ := by
        ext data
        simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion]
        change cut data = none ↔ ¬ ∃ n, fits r ζ T data n
        unfold cut
        split <;> simp_all
      rw [he]
      exact (MeasurableSet.iUnion (measurableSet_fits r ζ T)).compl
    | some n =>
      have he : {data | cut data = some n} = {data | fits r ζ T data n} ∩
          ⋂ k : Fin n, {data | fits r ζ T data k.val}ᶜ := by
        ext data
        simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
        unfold cut
        split
        · simp only [Option.some.injEq, Nat.find_eq_iff]
          exact and_congr_right fun _ ↦ ⟨fun h k ↦ h k.val k.isLt, fun h k hk ↦ h ⟨k, hk⟩⟩
        · next h =>
          constructor
          · intro he
            cases he
          · intro he
            exact (h ⟨n, he.1⟩).elim
      rw [he]
      exact (measurableSet_fits r ζ T n).inter
        (MeasurableSet.iInter fun k : Fin n ↦ (measurableSet_fits r ζ T k.val).compl)
  have hV (j : Option ℕ) : Measurable (V j) := by
    cases j with
    | none => exact measurable_fst
    | some n =>
      exact measurable_snd.comp (measurable_snd.comp (measurable_cappedConfiguration _ _ _ _))
  have he : decodeReactionState r ζ T = fun data ↦ V (cut data) data := by
    funext data
    simp only [cut, decodeReactionState]
    split <;> rfl
  rw [he]
  exact measurable_select_countable cut V hc hV

-- Recovery of the state of an existing time-change solution. Whenever a right-continuous integer
-- reaction path satisfies its time-change equation on a compact interval with finite integrated
-- clocks, the measurable evaluator returns its state at the end of the interval. This is a
-- recovery statement; it does not require that all drivers admit global solutions.
--
-- Source: derived here since some natural cap bounds all the actual clock readings.
theorem decodeReactionState_eq {ι : Type*} [Fintype ι] {d : ℕ}
    (w : ι → ℝ≥0 → ℕ) (r : ι → (Fin d → ℝ) → ℝ≥0) (ζ : ι → Fin d → ℤ)
    (x₀ : Fin d → ℤ) (T : ℝ≥0) (X : ℝ≥0 → Fin d → ℝ)
    (hm : ∀ i, Monotone (w i)) (hR : ∀ i, IsRightContinuous (w i)) (hzero : ∀ i, w i 0 = 0)
    (hX : IsRightContinuous X)
    (hI : ∀ i, IntegrableOn (fun t : ℝ ↦ (r i (X t.toNNReal) : ℝ)) (Icc 0 (T : ℝ)))
    (he : ∀ t ∈ Icc 0 T, X t = integerVector d x₀ +
      ∑ i, w i (intensityClock (r i ∘ X) 0 t) • integerVector d (ζ i)) :
    integerVector d (decodeReactionState r ζ T (x₀, w)) = X T := by
  classical
  have hc (n : ℕ) := clock_budget_and_state_simulate_stopped w r ζ x₀ T
    (fun _ ↦ (n : ℝ≥0)) X hm hR hzero hX hI he
  let c (i : ι) := intensityClock (r i ∘ X) 0 T
  obtain ⟨n, hn⟩ := exists_nat_ge (Finset.univ.sup c)
  have hf : fits r ζ T (x₀, w) n := (hc n).1.mp fun i ↦
    (Finset.le_sup (Finset.mem_univ i)).trans hn
  have h : ∃ n, fits r ζ T (x₀, w) n := ⟨n, hf⟩
  unfold decodeReactionState
  rw [dite_eq_left h]
  exact ((hc (Nat.find h)).2 ((hc (Nat.find h)).1.mpr (Nat.find_spec h))).1.symm

lemma decodeReactionState_zero {ι : Type*} [Fintype ι] {d : ℕ}
    (w : ι → ℝ≥0 → ℕ) (r : ι → (Fin d → ℝ) → ℝ≥0) (ζ : ι → Fin d → ℤ)
    (x₀ : Fin d → ℤ) (hm : ∀ i, Monotone (w i)) (hR : ∀ i, IsRightContinuous (w i))
    (hzero : ∀ i, w i 0 = 0) : decodeReactionState r ζ 0 (x₀, w) = x₀ := by
  have hc (i : ι) : IntegrableOn (fun _ : ℝ ↦ (r i (integerVector d x₀) : ℝ)) (Icc 0 0) := by
    simp
  have hh := decodeReactionState_eq w r ζ x₀ 0 (fun _ ↦ integerVector d x₀) hm hR hzero
    IsRightContinuous.const hc (by
      intro t ht
      have ht' : t = 0 := le_antisymm ht.2 ht.1
      simp [ht', intensityClock, hzero])
  exact integerVector_eq_of_dist_lt_one (by rw [hh, dist_self]; exact zero_lt_one)

end ProbabilityTheory.ReactionTimeChange
