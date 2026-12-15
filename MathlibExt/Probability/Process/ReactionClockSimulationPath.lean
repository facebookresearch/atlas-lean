/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionClockSimulation
public import MathlibExt.Probability.Process.IntegratedIntensityClock

/-! # Reading the state between recorded clock firings -/

@[expose] public section

open Filter Set Topology MeasureTheory
open WantedExt.Biology.LocalCommonReactionPathWanted ProbabilityTheory.ReactionTimeChange
open scoped NNReal Topology BigOperators

namespace ProbabilityTheory.ReactionFrozenStep

-- A schedule stops at its deadline. Only the first terminal index is used.
@[nolint docBlame] noncomputable def timeIndex (time : ℕ → ℝ≥0) (T : ℝ≥0)
    (hT : ∃ k, time k = T) (t : ℝ≥0) : ℕ := by
  classical
  exact Nat.find (show ∃ n, t < time (n + 1) ∨ time n = T from hT.imp fun _ h ↦ Or.inr h)

lemma timeIndex_spec {time : ℕ → ℝ≥0} {T : ℝ≥0} (hT : ∃ k, time k = T) (t : ℝ≥0) :
    t < time (timeIndex time T hT t + 1) ∨ time (timeIndex time T hT t) = T := by
  classical
  unfold timeIndex
  exact Nat.find_spec (show ∃ n, t < time (n + 1) ∨ time n = T from
    hT.imp fun _ h ↦ Or.inr h)

lemma timeIndex_le_of {time : ℕ → ℝ≥0} {T : ℝ≥0} (hT : ∃ k, time k = T) (t : ℝ≥0)
    {k : ℕ} (hk : t < time (k + 1) ∨ time k = T) : timeIndex time T hT t ≤ k :=
  Nat.find_min' _ hk

lemma timeIndex_mono {time : ℕ → ℝ≥0} {T : ℝ≥0} (hT : ∃ k, time k = T) :
    Monotone (timeIndex time T hT) := by
  intro s t hst
  exact timeIndex_le_of hT s ((timeIndex_spec hT t).imp hst.trans_lt id)

lemma timeIndex_rightContinuous {time : ℕ → ℝ≥0} {T : ℝ≥0} (hT : ∃ k, time k = T) :
    IsRightContinuous (timeIndex time T hT) := by
  intro t
  let j := timeIndex time T hT t
  have he : ∀ᶠ u in 𝓝 t, u < time (j + 1) ∨ time j = T := by
    rcases timeIndex_spec hT t with h | h
    · exact (eventually_lt_nhds h).mono fun _ hh ↦ Or.inl hh
    · exact Eventually.of_forall fun _ ↦ Or.inr h
  have hw := mem_nhdsWithin_of_mem_nhds (t := Ioi t) he
  refine continuousWithinAt_const.congr_of_eventuallyEq (f := fun _ ↦ j) ?_ rfl
  filter_upwards [hw, self_mem_nhdsWithin] with u hu hut
  exact le_antisymm (timeIndex_le_of hT u hu) (timeIndex_mono hT hut.le)

lemma timeIndex_cadlag {time : ℕ → ℝ≥0} {T : ℝ≥0} (hT : ∃ k, time k = T) :
    IsCadlag (timeIndex time T hT) :=
  ⟨timeIndex_rightContinuous hT, fun t ↦ ⟨_, (timeIndex_mono hT).tendsto_nhdsLT t⟩⟩

lemma time_at_index_le {time : ℕ → ℝ≥0} {T : ℝ≥0} (hT : ∃ k, time k = T)
    (h0 : time 0 = 0) (t : ℝ≥0) : time (timeIndex time T hT t) ≤ t := by
  by_contra! h
  cases hj : timeIndex time T hT t with
  | zero => rw [hj, h0] at h; exact h.not_ge zero_le
  | succ j =>
    rw [hj] at h
    have he := timeIndex_le_of hT t (k := j) (Or.inl h)
    omega

lemma timeIndex_eq_between {time : ℕ → ℝ≥0} {T : ℝ≥0} (hT : ∃ k, time k = T)
    (hmono : Monotone time) (hbound : ∀ k, time k ≤ T) {k : ℕ} {t : ℝ≥0}
    (hlo : time k ≤ t) (hhi : t < time (k + 1)) : timeIndex time T hT t = k := by
  refine le_antisymm (timeIndex_le_of hT t (Or.inl hhi)) (le_of_not_gt fun h ↦ ?_)
  have hh : time (timeIndex time T hT t + 1) ≤ t := (hmono (Nat.succ_le_of_lt h)).trans hlo
  rcases timeIndex_spec hT t with hs | hs
  · exact hs.not_ge hh
  · have hTk : T ≤ time k := hs.symm.trans_le (hmono h.le)
    exact hhi.not_ge ((hbound _).trans (hTk.trans hlo))

lemma timeIndex_same_time_at_deadline {time : ℕ → ℝ≥0} {T : ℝ≥0}
    (hT : ∃ k, time k = T) (hbound : ∀ k, time k ≤ T) : time (timeIndex time T hT T) = T := by
  rcases timeIndex_spec hT T with hs | hs
  · exact (hs.not_ge (hbound _)).elim
  · exact hs

-- Bounded drivers admit a time-change solution. For a finite family of right-continuous
-- nondecreasing counting paths that start at zero and are bounded, the finite next-event
-- simulation defines a càdlàg solution up to the chosen physical horizon. Its final operational
-- readings are the integrated rates along the solution. Rates can be zero at some states.
--
-- Source: derived here by reading the simulated state between firing times and integrating its
-- constant rates over each of those intervals.
theorem exists_time_change_solution_of_bounded_drivers {ι E : Type*} [Fintype ι]
    [AddCommMonoid E] [TopologicalSpace E] (w : ι → ℝ≥0 → ℕ)
    (rate : ι → E → ℝ≥0) (ζ : ι → E) (x₀ : E) (T : ℝ≥0) (q : ι → ℕ)
    (hm : ∀ i, Monotone (w i)) (hR : ∀ i, IsRightContinuous (w i))
    (hzero : ∀ i, w i 0 = 0) (hcap : ∀ i v, w i v ≤ q i) :
    ∃ X : ℝ≥0 → E, IsCadlag X ∧
      (∀ i, IntegrableOn (fun t : ℝ ↦ (rate i (X t.toNNReal) : ℝ)) (Icc 0 (T : ℝ))) ∧
      (∀ t ∈ Icc 0 T, X t = x₀ + ∑ i, w i (intensityClock (rate i ∘ X) 0 t) • ζ i) ∧
      (∀ i, intensityClock (rate i ∘ X) 0 T =
        (simulate w rate ζ x₀ T ((∑ j, q j) + 1)).2.1 i) ∧
      X T = (simulate w rate ζ x₀ T ((∑ j, q j) + 1)).2.2 := by
  let K := (∑ j, q j) + 1
  let a := simulate w rate ζ x₀ T
  let time (n : ℕ) := (a n).1
  let c (n : ℕ) := (a n).2.1
  let state (n : ℕ) := (a n).2.2
  have hK : time K = T := simulate_reaches_deadline w rate ζ x₀ T hm hR q hcap
  let hEx : ∃ k, time k = T := ⟨K, hK⟩
  let idx := timeIndex time T hEx
  let X := state ∘ idx
  have htime (n : ℕ) : time n ≤ T := by
    induction n with
    | zero => exact zero_le
    | succ n hn => exact time_advance_le w rate ζ x₀ T (a n) hn
  have hmono : Monotone time := monotone_nat_of_le_succ
    (fun n ↦ time_le_advance w rate ζ x₀ T (a n))
  have hidx (t : ℝ≥0) : idx t ≤ K := timeIndex_le_of hEx t (Or.inr hK)
  have hconst (n : ℕ) (t : ℝ≥0) (ht : t ∈ Ico (time n) (time (n + 1))) : X t = state n :=
    congrArg state (timeIndex_eq_between hEx hmono htime ht.1 ht.2)
  have hX : IsCadlag X := (timeIndex_cadlag hEx).continuous_comp continuous_of_discreteTopology
  have hInteg (i : ι) : IntegrableOn (fun t : ℝ ↦ (rate i (X t.toNNReal) : ℝ))
      (Icc 0 (T : ℝ)) := by
    let M : ℝ≥0 := (Finset.range (K + 1)).sup (fun n ↦ rate i (state n))
    have hM : IntegrableOn (fun _ : ℝ ↦ (M : ℝ)) (Icc 0 (T : ℝ)) :=
      integrableOn_const (ne_of_lt isCompact_Icc.measure_lt_top)
    have hmeas : Measurable (fun t : ℝ ↦ (rate i (X t.toNNReal) : ℝ)) :=
      (measurable_of_countable (fun n : ℕ ↦ (rate i (state n) : ℝ))).comp
        ((timeIndex_mono hEx).measurable.comp measurable_real_toNNReal)
    apply Integrable.mono hM hmeas.aestronglyMeasurable
    refine Eventually.of_forall fun t ↦ ?_
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), Real.norm_of_nonneg (NNReal.coe_nonneg M)]
    apply NNReal.coe_le_coe.mpr
    change rate i (state (idx t.toNNReal)) ≤ M
    exact Finset.le_sup (f := fun n ↦ rate i (state n))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hidx t.toNNReal)))
  have hRate (i : ι) (n : ℕ) :
      intensityClock (rate i ∘ X) (time n) (time (n + 1)) =
        rate i (state n) * (time (n + 1) - time n) := by
    apply intensityClock_eq_mul_of_const_on (hmono (Nat.le_succ _))
    intro t ht
    exact congrArg (rate i) (hconst n t ⟨ht.1.le, ht.2⟩)
  have htime_diff (n : ℕ) : time (n + 1) - time n = stepLength w rate T (a n) :=
    add_tsub_cancel_left _ _
  have hread (i : ι) (n : ℕ) : intensityClock (rate i ∘ X) 0 (time n) = c n i := by
    induction n with
    | zero => simp [time, c, a, simulate, intensityClock]
    | succ n hn =>
      have hst : time n ≤ time (n + 1) := hmono (Nat.le_succ _)
      have hi := (hInteg i).mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr (htime (n + 1))))
      rw [← intensityClock_add_adjacent zero_le hst hi, hn, hRate, htime_diff]
      rfl
  have hstate (n : ℕ) : state n = x₀ + ∑ i, w i (c n i) • ζ i := by
    cases n with
    | zero => simp [state, c, a, simulate, hzero]
    | succ n =>
      change x₀ + ∑ i, PoissonProcess.readAt (w i, c (n + 1) i) • ζ i = _
      simp only [PoissonProcess.readAt_eq_apply (hR _)]
  have hreadT (i : ι) : intensityClock (rate i ∘ X) 0 T = c K i :=
    (congrArg (intensityClock (rate i ∘ X) 0) hK.symm).trans (hread i K)
  have hpath : ∀ t ∈ Icc 0 T,
      X t = x₀ + ∑ i, w i (intensityClock (rate i ∘ X) 0 t) • ζ i := by
    intro t ht
    let n := idx t
    have hlo : time n ≤ t := time_at_index_le hEx rfl t
    have he (i : ι) : intensityClock (rate i ∘ X) 0 t =
        c n i + rate i (state n) * (t - time n) := by
      have hsub : intensityClock (rate i ∘ X) (time n) t = rate i (state n) * (t - time n) := by
        apply intensityClock_eq_mul_of_const_on hlo
        intro u hu
        rcases timeIndex_spec hEx t with hbefore | heq
        · exact congrArg (rate i) (hconst n u ⟨hu.1.le, hu.2.trans hbefore⟩)
        · have hle : t ≤ time n := ht.2.trans (le_of_eq heq.symm)
          exact (hu.1.not_ge (hu.2.le.trans hle)).elim
      have hi := (hInteg i).mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht.2))
      rw [← intensityClock_add_adjacent zero_le hlo hi, hread, hsub]
    have heq (i : ι) : w i (intensityClock (rate i ∘ X) 0 t) = w i (c n i) := by
      rw [he]
      rcases timeIndex_spec hEx t with hbefore | hstop
      · have hr : t - time n < stepLength w rate T (a n) := by
          rw [← htime_diff n]
          apply lt_tsub_iff_right.mpr
          rwa [tsub_add_cancel_of_le hlo]
        exact count_eq_before_delay w hm hR (c n) (fun j ↦ rate j (state n))
          (T - time n) (t - time n) hr i
      · have ht' : t = time n := le_antisymm (ht.2.trans (le_of_eq hstop.symm)) hlo
        simp only [ht', tsub_self, mul_zero, add_zero]
    change state n = _
    rw [hstate]
    simp only [heq]
  refine ⟨X, hX, hInteg, hpath, hreadT, ?_⟩
  change X T = state K
  rw [hpath T ⟨zero_le, le_rfl⟩, hstate K]
  simp only [hreadT]

end ProbabilityTheory.ReactionFrozenStep
