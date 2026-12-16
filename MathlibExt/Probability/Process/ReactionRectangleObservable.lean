/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonStoppingLine
public import MathlibExt.Probability.Process.PoissonPadWindow
public import MathlibExt.Probability.Process.ReactionClockBudget
public import MathlibExt.Probability.Process.ReactionClockSimulationPath

/-! # Observing a reaction clock budget from a finite Poisson rectangle -/

@[expose] public section

open Set Filter MeasureTheory Topology
open scoped NNReal Topology MeasureTheory BigOperators

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted

open ProbabilityTheory PoissonProcess PoissonStoppingLine ReactionFrozenStep

-- Computing a clock budget from the stopped counting paths. For a right-continuous solution of
-- the integer time-change equations, whether its operational readings at a fixed physical horizon
-- are below prescribed bounds can be decided by simulating only the stopped counting paths and
-- initial state. A finite number of simulation steps suffices: one more than the sum of the
-- counts at the operational bounds.
--
-- Source: derived here by applying time-change uniqueness to the bounded-driver simulation.
theorem clock_budget_and_state_simulate_stopped {ι : Type*} [Fintype ι] {d : ℕ}
    (w : ι → ℝ≥0 → ℕ) (r : ι → (Fin d → ℝ) → ℝ≥0) (ζ : ι → Fin d → ℤ)
    (x₀ : Fin d → ℤ) (T : ℝ≥0) (u : ι → ℝ≥0) (X : ℝ≥0 → Fin d → ℝ)
    (hm : ∀ i, Monotone (w i)) (hR : ∀ i, IsRightContinuous (w i)) (hzero : ∀ i, w i 0 = 0)
    (hX : IsRightContinuous X)
    (hI : ∀ i, IntegrableOn (fun t : ℝ ↦ (r i (X t.toNNReal) : ℝ)) (Icc 0 (T : ℝ)))
    (he : ∀ t ∈ Icc 0 T, X t = integerVector d x₀ +
      ∑ i, w i (intensityClock (r i ∘ X) 0 t) • integerVector d (ζ i)) :
    ((∀ i, intensityClock (r i ∘ X) 0 T ≤ u i) ↔
      (simulate (fun i s ↦ w i (min (u i) s)) (fun i z ↦ r i (integerVector d z)) ζ x₀ T
        ((∑ i, w i (u i)) + 1)).2.1 ≤ u) ∧
    ((∀ i, intensityClock (r i ∘ X) 0 T ≤ u i) →
      let config := simulate (fun i s ↦ w i (min (u i) s))
        (fun i z ↦ r i (integerVector d z)) ζ x₀ T ((∑ i, w i (u i)) + 1)
      X T = integerVector d config.2.2 ∧
        ∀ i, intensityClock (r i ∘ X) 0 T = config.2.1 i) := by
  let capped (i : ι) (s : ℝ≥0) := w i (min (u i) s)
  let rate (i : ι) (z : Fin d → ℤ) := r i (integerVector d z)
  have hm' (i : ι) : Monotone (capped i) := fun _ _ h ↦ hm i (min_le_min_left _ h)
  have hr' (i : ι) : IsRightContinuous (capped i) := rightContinuous_cap (hR i) (u i)
  have h0 (i : ι) : capped i 0 = 0 := by simp [capped, hzero]
  have hcap (i : ι) (t : ℝ≥0) : capped i t ≤ w i (u i) := hm i (min_le_left _ _)
  obtain ⟨Y₀, hY₀, hIY₀, hYeq, hYread, hYstate⟩ := exists_time_change_solution_of_bounded_drivers
    capped rate ζ x₀ T (fun i ↦ w i (u i)) hm' hr' h0 hcap
  let Y := integerVector d ∘ Y₀
  have hY : IsRightContinuous Y := hY₀.isRightContinuous.continuous_comp
    continuous_of_discreteTopology
  have hEq (t : ℝ≥0) (ht : t ∈ Icc 0 T) : Y t = integerVector d x₀ +
      ∑ i, capped i (intensityClock (r i ∘ Y) 0 t) • integerVector d (ζ i) := by
    change integerVector d (Y₀ t) = _
    rw [hYeq t ht, map_add, map_sum]
    simp only [map_nsmul]
    rfl
  have hc (i : ι) : EqOn (w i) (capped i) (Iic (u i)) := fun s hs ↦ by
    change s ≤ u i at hs
    change w i s = w i (min (u i) s)
    rw [min_eq_right hs]
  have hIY (i : ι) : IntegrableOn (fun t : ℝ ↦ (r i (Y t.toNNReal) : ℝ)) (Icc 0 (T : ℝ)) := hIY₀ i
  refine ⟨?_, fun h ↦ ?_⟩
  · refine (reaction_clock_budget_iff X Y x₀ T w capped r ζ u hX hY hI hIY hc he hEq).trans ?_
    change (∀ i, intensityClock (rate i ∘ Y₀) 0 T ≤ u i) ↔ _
    simp only [hYread, Pi.le_def]
    rfl
  · have heq := reaction_paths_agree_within_clock_budget X Y x₀ T w capped r ζ u
      hX hY hI hc he hEq h
    refine ⟨(heq ⟨zero_le, le_rfl⟩).trans (congrArg (integerVector d) hYstate), fun i ↦ ?_⟩
    have hh : intensityClock (r i ∘ X) 0 T = intensityClock (r i ∘ Y) 0 T :=
      intensityClock_congr_Ioo zero_le (fun t ht ↦ congrArg (r i) (heq ⟨ht.1.le, ht.2.le⟩))
    exact hh.trans (hYread i)

-- State, accumulated clock readings, and the count observations through those readings.
abbrev ReactionReadings (ι : Type*) (d : ℕ) :=
  (Fin d → ℝ) × (ι → ℝ≥0) × (ι → ℝ≥0 → ℕ)

-- Initial input and all observations made by a reaction equation up to physical time `T`.
noncomputable def observedReactionHistory {ι Ω : Type*} {d : ℕ}
    (N : ι → ℝ≥0 → Ω → ℕ) (I : Ω → Fin d → ℤ) (X : Ω → ℝ≥0 → Fin d → ℝ)
    (r : ι → (Fin d → ℝ) → ℝ≥0) (T : ℝ≥0) (ω : Ω) :
    (Fin d → ℤ) × (Iic T → ReactionReadings ι d) :=
  (I ω, fun t ↦
    let clock (i : ι) := intensityClock (r i ∘ X ω) 0 t.val
    (X ω t.val, clock, fun i v ↦ PoissonProcess.readAt (fun s ↦ N i s ω, min (clock i) v)))

-- A reaction clock rectangle and its full observed history are measurable up to null sets.
-- Intersect an event of the state, clock, and count history through a physical horizon with the
-- condition that all clocks are within prescribed bounds. The intersection agrees almost surely
-- with an event measurable from the initial state and the drivers stopped at those bounds.
--
-- Source: derived here by computing the historical configurations by finite stopped simulations.
theorem ae_rectangle_and_history_observable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} (N : ι → ℝ≥0 → Ω → ℕ) (r : ι → (Fin d → ℝ) → ℝ≥0)
    (ζ : ι → Fin d → ℤ)
    (I : Ω → Fin d → ℤ) (X : Ω → ℝ≥0 → Fin d → ℝ) (T : ℝ≥0) (u : ι → ℝ≥0)
    (h : ∀ᵐ ω ∂P, (∀ i, Monotone (fun t ↦ N i t ω)) ∧
      (∀ i, IsRightContinuous (fun t ↦ N i t ω)) ∧ (∀ i, N i 0 ω = 0) ∧
      IsRightContinuous (X ω) ∧
      (∀ i, IntegrableOn (fun t : ℝ ↦ (r i (X ω t.toNNReal) : ℝ)) (Icc 0 (T : ℝ))) ∧
      (∀ t ∈ Icc 0 T, X ω t = integerVector d (I ω) +
        ∑ i, N i (intensityClock (r i ∘ X ω) 0 t) ω • integerVector d (ζ i)))
    {C : Set ((Fin d → ℤ) × (Iic T → ReactionReadings ι d))} (hC : MeasurableSet C) :
    ∃ A : Set Ω, MeasurableSet[rectanglePastWithInitial I N u] A ∧
      A =ᵐ[P] (observedReactionHistory N I X r T ⁻¹' C ∩
        {ω | ∀ i, intensityClock (r i ∘ X ω) 0 T ≤ u i}) := by
  let S := rectanglePastWithInitial I N u
  let W := past N u
  let _ : MeasurableSpace Ω := S
  have hm : Measurable (fun ω ↦ (I ω, W ω)) := Measurable.of_comap_le le_rfl
  let r' (i : ι) (z : Fin d → ℤ) := r i (integerVector d z)
  let F (t : ℝ≥0) (ω : Ω) := simulate (W ω) r' ζ (I ω) t ((∑ i, W ω i (u i)) + 1)
  have hF (t : ℝ≥0) : Measurable (F t) :=
    measurable_simulate_at_cap (measurable_snd.comp hm) (measurable_fst.comp hm) r' ζ t u
  let D : Set Ω := {ω | ∀ i, (F T ω).2.1 i ≤ u i}
  have hD : MeasurableSet D := by
    have he : D = ⋂ i, {ω | (F T ω).2.1 i ≤ u i} := by ext ω; simp [D]
    rw [he]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le
      ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp (hF T))))
      measurable_const
  let G (ω : Ω) : (Fin d → ℤ) × (Iic T → ReactionReadings ι d) :=
    (I ω, fun t ↦ (integerVector d (F t.val ω).2.2, (F t.val ω).2.1,
      fun i v ↦ PoissonProcess.readAt (W ω i, min ((F t.val ω).2.1 i) v)))
  have hG : Measurable G := by
    apply (measurable_fst.comp hm).prodMk
    apply Measurable.of_eval
    intro t
    have hs : Measurable (fun ω ↦ integerVector d (F t.val ω).2.2) :=
      (measurable_of_countable (integerVector d)).comp
        (measurable_snd.comp (measurable_snd.comp (hF t.val)))
    have hc : Measurable (fun ω ↦ (F t.val ω).2.1) :=
      measurable_fst.comp (measurable_snd.comp (hF t.val))
    refine hs.prodMk (hc.prodMk (Measurable.of_eval fun i ↦ Measurable.of_eval fun v ↦ ?_))
    have hwi : Measurable (fun ω ↦ W ω i) := (measurable_pi_apply i).comp (measurable_snd.comp hm)
    have hci : Measurable (fun ω ↦ (F t.val ω).2.1 i) := (measurable_pi_apply i).comp hc
    exact PoissonProcess.measurable_readAt.comp (hwi.prodMk (hci.min measurable_const))
  refine ⟨G ⁻¹' C ∩ D, (hG hC).inter hD, ?_⟩
  filter_upwards [h] with ω hω
  rcases hω with ⟨hmono, hright, hzero, hX, hI, he⟩
  have hcount (i : ι) : W ω i (u i) = N i (u i) ω := by
    change N i (min (u i) (u i)) ω = _
    rw [min_self]
  have hstop (t : Iic T) :
      ((∀ i, intensityClock (r i ∘ X ω) 0 t.val ≤ u i) ↔ (F t.val ω).2.1 ≤ u) ∧
      ((∀ i, intensityClock (r i ∘ X ω) 0 t.val ≤ u i) →
        X ω t.val = integerVector d (F t.val ω).2.2 ∧
          ∀ i, intensityClock (r i ∘ X ω) 0 t.val = (F t.val ω).2.1 i) := by
    have hn := clock_budget_and_state_simulate_stopped (fun i t ↦ N i t ω)
      r ζ (I ω) t.val u (X ω) hmono hright hzero hX
      (fun i ↦ (hI i).mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr t.2)))
      (fun s hs ↦ he s ⟨hs.1, hs.2.trans t.2⟩)
    have hw : W ω = fun i s ↦ N i (min (u i) s) ω := by funext i s; rfl
    simpa only [F, hcount, hw, r'] using hn
  have hDT : (∀ i, intensityClock (r i ∘ X ω) 0 T ≤ u i) ↔ ω ∈ D :=
    (hstop ⟨T, le_rfl⟩).1
  have heq (hB : ∀ i, intensityClock (r i ∘ X ω) 0 T ≤ u i) :
      G ω = observedReactionHistory N I X r T ω := by
    refine Prod.ext ?_ ?_
    · rfl
    funext t
    have hBt (i : ι) : intensityClock (r i ∘ X ω) 0 t.val ≤ u i :=
      ((monotoneOn_intensityClock (hI i)) ⟨zero_le, t.2⟩ ⟨zero_le, le_rfl⟩ t.2).trans (hB i)
    obtain ⟨hstate, hclock⟩ := (hstop t).2 hBt
    apply Prod.ext hstate.symm
    apply Prod.ext (funext fun i ↦ (hclock i).symm)
    funext i v
    let q := intensityClock (r i ∘ X ω) 0 t.val
    change PoissonProcess.readAt (W ω i, min ((F t.val ω).2.1 i) v) =
      PoissonProcess.readAt (fun s ↦ N i s ω, min q v)
    rw [← hclock i, PoissonProcess.readAt_eq_apply (hright i)]
    have hwR : IsRightContinuous (W ω i) := rightContinuous_cap (hright i) (u i)
    rw [PoissonProcess.readAt_eq_apply hwR]
    change N i (min (u i) (min q v)) ω = N i (min q v) ω
    rw [min_eq_right ((min_le_left q v).trans (hBt i))]
  constructor
  · rintro ⟨hC', hb⟩
    have hB := hDT.mpr hb
    refine ⟨?_, hB⟩
    change observedReactionHistory N I X r T ω ∈ C
    rw [← heq hB]
    exact hC'
  · rintro ⟨hC', hB⟩
    refine ⟨?_, hDT.mp hB⟩
    change G ω ∈ C
    rw [heq hB]
    exact hC'

end ProbabilityTheory.ReactionTimeChange
