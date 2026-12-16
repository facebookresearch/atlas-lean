/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionClockSimulationPath
public import MathlibExt.Probability.Process.PoissonPadWindow
public import MathlibExt.Probability.Process.ReactionTimeChangeFirstEvent
public import MathlibExt.Probability.Process.ReactionTimeChangeUniqueness
public import MathlibExt.Probability.Process.ReactionPathDecoder

/-! # Solving a cell from at most one count in a bounded clock rectangle -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal BigOperators

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted

open ProbabilityTheory PoissonProcess ReactionFrozenStep

lemma intensityClock_le_mul_of_le_on {a : ℝ≥0 → ℝ≥0} {s t M : ℝ≥0} (hst : s ≤ t)
    (hI : IntegrableOn (fun v : ℝ ↦ (a v.toNNReal : ℝ)) (Icc (s : ℝ) (t : ℝ)))
    (hle : ∀ v ∈ Icc s t, a v ≤ M) : intensityClock a s t ≤ M * (t - s) := by
  have hc : intensityClock (fun _ ↦ M) s t = M * (t - s) :=
    intensityClock_eq_mul_of_const_on hst (fun _ _ ↦ rfl)
  rw [← hc]
  unfold intensityClock
  apply Real.toNNReal_mono
  apply integral_mono_ae (hI.mono_set Ioc_subset_Icc_self)
    ((integrableOn_const (C := (M : ℝ))
      (μ := volume) (ne_of_lt isCompact_Icc.measure_lt_top)).mono_set Ioc_subset_Icc_self)
  filter_upwards [ae_restrict_mem (s := Ioc (s : ℝ) (t : ℝ)) measurableSet_Ioc] with v hv
  have hv0 : 0 ≤ v := (NNReal.coe_nonneg s).trans hv.1.le
  have he : (v.toNNReal : ℝ) = v := Real.coe_toNNReal _ hv0
  exact NNReal.coe_le_coe.mpr (hle v.toNNReal
    ⟨NNReal.coe_le_coe.mp (he.symm ▸ hv.1.le), NNReal.coe_le_coe.mp (he.symm ▸ hv.2)⟩)

private lemma sum_jumps_eq_zero_or_one {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    (n : ι → ℕ) (ζ : ι → E) (h : ∑ i, n i ≤ 1) :
    (∑ i, n i • ζ i) = 0 ∨ ∃ i, (∑ j, n j • ζ j) = ζ i := by
  classical
  by_cases hp : ∃ i, 0 < n i
  · obtain ⟨i, hi⟩ := hp
    have he : n i = 1 := by
      have hn := (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (n j)) (Finset.mem_univ i)).trans h
      omega
    have hj (j : ι) (hne : j ≠ i) : n j = 0 := by
      have hpair : n j + n i ≤ ∑ k, n k := by
        rw [← Finset.sum_pair hne]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ zero_le)
      omega
    refine Or.inr ⟨i, ?_⟩
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hj j hji]) (by simp), he, one_nsmul]
  · refine Or.inl (Finset.sum_eq_zero fun i _ ↦ ?_)
    rw [Nat.eq_zero_of_not_pos (fun hn ↦ hp ⟨i, hn⟩), zero_nsmul]

-- One-event cells do not need globally bounded rates. For a finite family of right-continuous
-- counting paths starting at zero, suppose their total count through the common cap `M * T` is at
-- most one. Bound the rates only at the initial state and its one-jump neighbours by `M`. Then
-- there is a time-change solution through `T` with clocks below the cap. Each of its values is
-- the initial state or a one-jump neighbour, and the total number of consumed counts is at most
-- one.
--
-- Source: derived here by solving first with bounded drivers and proving the solution fits the
-- cap.
theorem exists_time_change_solution_oneEvent {ι E : Type*} [Fintype ι]
    [AddCommMonoid E] [TopologicalSpace E] (w : ι → ℝ≥0 → ℕ)
    (rate : ι → E → ℝ≥0) (ζ : ι → E) (x₀ : E) (T M : ℝ≥0)
    (hm : ∀ i, Monotone (w i)) (hR : ∀ i, IsRightContinuous (w i))
    (h0 : ∀ i, w i 0 = 0) (hbudget : ∑ i, w i (M * T) ≤ 1)
    (hM : ∀ i, rate i x₀ ≤ M ∧ ∀ j, rate i (x₀ + ζ j) ≤ M) :
    ∃ X : ℝ≥0 → E, IsCadlag X ∧
      (∀ i, IntegrableOn (fun t : ℝ ↦ (rate i (X t.toNNReal) : ℝ)) (Icc 0 (T : ℝ))) ∧
      (∀ t ∈ Icc 0 T, X t = x₀ + ∑ i, w i (intensityClock (rate i ∘ X) 0 t) • ζ i) ∧
      ∀ t ∈ Icc 0 T, (∀ i, intensityClock (rate i ∘ X) 0 t ≤ M * T) ∧
        (∑ i, w i (intensityClock (rate i ∘ X) 0 t)) ≤ 1 := by
  let q := M * T
  let v (i : ι) (t : ℝ≥0) := w i (min q t)
  have hvm (i : ι) : Monotone (v i) := fun _ _ h ↦ hm i (min_le_min_left _ h)
  have hvR (i : ι) : IsRightContinuous (v i) := rightContinuous_cap (hR i) q
  have hv0 (i : ι) : v i 0 = 0 := by simp [v, h0]
  have hvc (i : ι) (t : ℝ≥0) : v i t ≤ w i q := hm i (min_le_left _ _)
  obtain ⟨X, hX, hI, hE, _, _⟩ := exists_time_change_solution_of_bounded_drivers
    v rate ζ x₀ T (fun i ↦ w i q) hvm hvR hv0 hvc
  have hrate (i : ι) (t : ℝ≥0) (ht : t ∈ Icc 0 T) : rate i (X t) ≤ M := by
    let n (j : ι) := v j (intensityClock (rate j ∘ X) 0 t)
    have hb : ∑ j, n j ≤ 1 := (Finset.sum_le_sum fun j _ ↦ hvc j _).trans hbudget
    rcases sum_jumps_eq_zero_or_one n ζ hb with hno | ⟨j, hj⟩
    · have hx : X t = x₀ + ∑ j, n j • ζ j := hE t ht
      rw [hx, hno, add_zero]
      exact (hM i).1
    · have hx : X t = x₀ + ∑ j, n j • ζ j := hE t ht
      rw [hx, hj]
      exact (hM i).2 j
  have hReading (i : ι) (t : ℝ≥0) (ht : t ∈ Icc 0 T) :
      intensityClock (rate i ∘ X) 0 t ≤ q := by
    apply le_trans ((monotoneOn_intensityClock (hI i)) ht ⟨zero_le, le_rfl⟩ ht.2)
    change intensityClock (fun v ↦ rate i (X v)) 0 T ≤ M * T
    simpa only [tsub_zero] using intensityClock_le_mul_of_le_on zero_le (hI i) (hrate i)
  have he (t : ℝ≥0) (ht : t ∈ Icc 0 T) (i : ι) :
      v i (intensityClock (rate i ∘ X) 0 t) = w i (intensityClock (rate i ∘ X) 0 t) := by
    change w i (min q (intensityClock (rate i ∘ X) 0 t)) = _
    rw [min_eq_right (hReading i t ht)]
  refine ⟨X, hX, hI, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simpa only [he t ht] using hE t ht
  · exact ⟨fun i ↦ hReading i t ht,
      (Finset.sum_le_sum fun i _ ↦ hm i (hReading i t ht)).trans hbudget⟩

-- An integer reaction path agrees with frozen rates on a one-event cell. If the driving budget
-- and the rates at the initial state and one-jump neighbours satisfy the one-event bound, any
-- right-continuous solution has the frozen-rate path throughout the cell. No global rate bound is
-- imposed.
--
-- Source: derived here by comparing with the bounded-driver solution and then freezing its
-- counts.
theorem reaction_eq_frozen_of_oneEvent {ι : Type*} [Fintype ι] {d : ℕ}
    (w : ι → ℝ≥0 → ℕ) (r : ι → (Fin d → ℝ) → ℝ≥0) (ζ : ι → Fin d → ℤ)
    (x₀ : Fin d → ℤ) (T M : ℝ≥0) (X : ℝ≥0 → Fin d → ℝ)
    (hm : ∀ i, Monotone (w i)) (hR : ∀ i, IsRightContinuous (w i)) (h0 : ∀ i, w i 0 = 0)
    (hbudget : ∑ i, w i (M * T) ≤ 1)
    (hM : ∀ i, r i (integerVector d x₀) ≤ M ∧
      ∀ j, r i (integerVector d (x₀ + ζ j)) ≤ M)
    (hX : IsRightContinuous X)
    (hE : ∀ t ∈ Icc 0 T, X t = integerVector d x₀ +
      ∑ i, w i (intensityClock (r i ∘ X) 0 t) • integerVector d (ζ i)) :
    EqOn X (fun t ↦ integerVector d (x₀ + ∑ i, w i (r i (integerVector d x₀) * t) • ζ i))
      (Icc 0 T) := by
  let rate (i : ι) (x : Fin d → ℤ) := r i (integerVector d x)
  obtain ⟨Y₀, hY₀, hI, hYeq, hBound⟩ := exists_time_change_solution_oneEvent
    w rate ζ x₀ T M hm hR h0 hbudget hM
  let Y := integerVector d ∘ Y₀
  have hY : IsRightContinuous Y := hY₀.isRightContinuous.continuous_comp
    continuous_of_discreteTopology
  have hEq (t : ℝ≥0) (ht : t ∈ Icc 0 T) : Y t = integerVector d x₀ +
      ∑ i, w i (intensityClock (r i ∘ Y) 0 t) • integerVector d (ζ i) := by
    change integerVector d (Y₀ t) = _
    rw [hYeq t ht, map_add, map_sum]
    simp only [map_nsmul]
    rfl
  intro t ht
  have heq := reaction_time_change_eqOn_integer X Y x₀ T w r ζ hX hY hE hEq ht
  have hu (i : ι) : intensityClock (rate i ∘ Y₀) 0 t ≤ M * T ∧ rate i x₀ * t ≤ M * T :=
    ⟨(hBound t ht).1 i, mul_le_mul (hM i).1 ht.2 zero_le zero_le⟩
  have hIt (i : ι) := (hI i).mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht.2))
  have hh := counts_eq_frozen_of_at_most_one_of_rightContinuous w rate ζ Y₀ x₀ t
    (fun _ ↦ M * T) hm hR hIt (fun v hv ↦ hYeq v ⟨hv.1, hv.2.trans ht.2⟩) hu hbudget
  change X t = _
  rw [heq]
  change integerVector d (Y₀ t) = _
  rw [hYeq t ht]
  simp only [hh, rate]

-- Decoded evaluations on a one-event cell. The measurable decoder agrees with the frozen-rate
-- expression throughout the cell as soon as the one-event bound holds. This does not assume an
-- already given local reaction path on that probability space.
--
-- Source: derived here by decoding the solution constructed from the bounded drivers.
theorem decodeReactionState_eq_frozen_of_oneEvent {ι : Type*} [Fintype ι] {d : ℕ}
    (w : ι → ℝ≥0 → ℕ) (r : ι → (Fin d → ℝ) → ℝ≥0) (ζ : ι → Fin d → ℤ)
    (x₀ : Fin d → ℤ) (T M : ℝ≥0)
    (hm : ∀ i, Monotone (w i)) (hR : ∀ i, IsRightContinuous (w i)) (h0 : ∀ i, w i 0 = 0)
    (hbudget : ∑ i, w i (M * T) ≤ 1)
    (hM : ∀ i, r i (integerVector d x₀) ≤ M ∧
      ∀ j, r i (integerVector d (x₀ + ζ j)) ≤ M) {t : ℝ≥0} (ht : t ≤ T) :
    decodeReactionState r ζ t (x₀, w) = x₀ + ∑ i, w i (r i (integerVector d x₀) * t) • ζ i := by
  let rate (i : ι) (x : Fin d → ℤ) := r i (integerVector d x)
  obtain ⟨Y₀, hY₀, hI, hEq, hBound⟩ := exists_time_change_solution_oneEvent
    w rate ζ x₀ T M hm hR h0 hbudget hM
  let Y := integerVector d ∘ Y₀
  have hY : IsRightContinuous Y := hY₀.isRightContinuous.continuous_comp
    continuous_of_discreteTopology
  have hEqY (v : ℝ≥0) (hv : v ∈ Icc 0 t) : Y v = integerVector d x₀ +
      ∑ i, w i (intensityClock (r i ∘ Y) 0 v) • integerVector d (ζ i) := by
    change integerVector d (Y₀ v) = _
    rw [hEq v ⟨hv.1, hv.2.trans ht⟩, map_add, map_sum]
    simp only [map_nsmul]
    rfl
  have hIt (i : ι) := (hI i).mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))
  have he := decodeReactionState_eq w r ζ x₀ t Y hm hR h0 hY hIt hEqY
  have hu (i : ι) : intensityClock (rate i ∘ Y₀) 0 t ≤ M * T ∧ rate i x₀ * t ≤ M * T :=
    ⟨(hBound t ⟨zero_le, ht⟩).1 i, mul_le_mul (hM i).1 ht zero_le zero_le⟩
  have hF := counts_eq_frozen_of_at_most_one_of_rightContinuous w rate ζ Y₀ x₀ t
    (fun _ ↦ M * T) hm hR hIt (fun v hv ↦ hEq v ⟨hv.1, hv.2.trans ht⟩) hu hbudget
  have hYt := hEq t ⟨zero_le, ht⟩
  simp only [hF, rate] at hYt
  change integerVector d (decodeReactionState r ζ t (x₀, w)) = integerVector d (Y₀ t) at he
  rw [hYt] at he
  exact integerVector_eq_of_dist_lt_one (by rw [he, dist_self]; exact zero_lt_one)

end ProbabilityTheory.ReactionTimeChange
