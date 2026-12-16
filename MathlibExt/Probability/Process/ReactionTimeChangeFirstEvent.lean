/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ClockFirstCrossing
public import MathlibExt.Probability.Process.IntegratedIntensityClock
public import MathlibExt.Probability.Process.PoissonMeasurableThreshold

/-! # The first firing of time-changed counting paths -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal BigOperators

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted

-- First firing agrees with frozen rates. A state path obtained by integrating its state-dependent
-- rates against counting drivers stays in its initial state before the first firing. There is a
-- firing by time $T$ if and only if at least one counting driver fires by its initial rate times
-- $T$. A driver is required to count a first event at the given threshold and all later times, so
-- equality at the threshold is included.
--
-- Source: derived here by combining the constant pre-firing rate with the first-crossing lemma.
theorem exists_firing_iff_frozen {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    (N : ι → ℝ≥0 → ℕ) (b : ι → ℝ≥0) (rate : ι → E → ℝ≥0) (ζ : ι → E)
    (X : ℝ≥0 → E) (x₀ : E) (T : ℝ≥0)
    (hthreshold : ∀ i s, 0 < N i s ↔ b i ≤ s)
    (hI : ∀ i, IntegrableOn (fun v : ℝ ↦ (rate i (X v.toNNReal) : ℝ)) (Icc 0 (T : ℝ)))
    (hX : ∀ t ∈ Icc 0 T, X t = x₀ + ∑ i, N i (intensityClock (rate i ∘ X) 0 t) • ζ i) :
    (∃ i, 0 < N i (intensityClock (rate i ∘ X) 0 T)) ↔
      ∃ i, 0 < N i (rate i x₀ * T) := by
  simp only [hthreshold]
  apply ProbabilityTheory.exists_clock_threshold_iff_exists_mul
  · exact fun i ↦ continuousOn_intensityClock zero_le (hI i)
  · exact fun i ↦ monotoneOn_intensityClock (hI i)
  · intro t ht he i
    refine (intensityClock_eq_mul_of_const_on (c := rate i x₀) (zero_le : 0 ≤ t) ?_).trans ?_
    · intro v hv
      have hval : v ∈ Icc (0 : ℝ≥0) T := ⟨hv.1.le, hv.2.le.trans ht.2⟩
      have hz (j : ι) : N j (intensityClock (rate j ∘ X) 0 v) = 0 := by
        apply Nat.eq_zero_of_not_pos
        rw [hthreshold]
        exact (he v ⟨hv.1.le, hv.2⟩ j).not_ge
      change rate i (X v) = rate i x₀
      rw [hX v hval]
      simp only [hz, zero_nsmul, Finset.sum_const_zero, add_zero]
    · rw [tsub_zero]

-- Counts below a common one-event budget coincide once they agree on whether any event fired.
private lemma eq_of_le_budget_of_exists_pos_iff {ι : Type*} [Fintype ι] {f g p : ι → ℕ}
    (hf : ∀ i, f i ≤ p i) (hg : ∀ i, g i ≤ p i) (hp : ∑ i, p i ≤ 1)
    (he : (∃ i, 0 < f i) ↔ ∃ i, 0 < g i) : f = g := by
  classical
  by_cases hex : ∃ i, 0 < f i
  · obtain ⟨i, hi⟩ := hex
    have hpi : 0 < p i := hi.trans_le (hf i)
    have hz (j : ι) (hij : i ≠ j) : p j = 0 := by
      have hpair : p i + p j ≤ ∑ k, p k := by
        rw [← Finset.sum_pair hij]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ zero_le)
      omega
    have hpi1 : p i ≤ 1 := (Finset.single_le_sum (fun k _ ↦ Nat.zero_le (p k))
      (Finset.mem_univ i)).trans hp
    obtain ⟨j, hj⟩ := he.mp ⟨i, hi⟩
    have hij : i = j := by
      by_contra hne
      have hj' := hg j
      rw [hz j hne] at hj'
      omega
    subst j
    funext k
    by_cases hik : i = k
    · subst k
      have hfi := hf i
      have hgi := hg i
      omega
    · have hfk := hf k
      have hgk := hg k
      rw [hz k hik] at hfk hgk
      omega
  · funext i
    have hf0 : ¬ 0 < f i := fun hi ↦ hex ⟨i, hi⟩
    have hg0 : ¬ 0 < g i := fun hi ↦ hex (he.mpr ⟨i, hi⟩)
    omega

-- Matching all counts on a one-event interval. On a cell containing at most one event in a common
-- envelope for the actual and frozen clocks, every endpoint count of a state-dependent time
-- change agrees with the endpoint count computed using the initial rates.
--
-- Source: derived here from the first-firing equivalence and the common one-event envelope.
theorem counts_eq_frozen_of_at_most_one {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    (N : ι → ℝ≥0 → ℕ) (b : ι → ℝ≥0) (rate : ι → E → ℝ≥0) (ζ : ι → E)
    (X : ℝ≥0 → E) (x₀ : E) (T : ℝ≥0) (upper : ι → ℝ≥0)
    (hthreshold : ∀ i s, 0 < N i s ↔ b i ≤ s) (hm : ∀ i, Monotone (N i))
    (hI : ∀ i, IntegrableOn (fun v : ℝ ↦ (rate i (X v.toNNReal) : ℝ)) (Icc 0 (T : ℝ)))
    (hX : ∀ t ∈ Icc 0 T, X t = x₀ + ∑ i, N i (intensityClock (rate i ∘ X) 0 t) • ζ i)
    (hupper : ∀ i, intensityClock (rate i ∘ X) 0 T ≤ upper i ∧ rate i x₀ * T ≤ upper i)
    (hbudget : ∑ i, N i (upper i) ≤ 1) :
    ∀ i, N i (intensityClock (rate i ∘ X) 0 T) = N i (rate i x₀ * T) := by
  have h := eq_of_le_budget_of_exists_pos_iff (p := fun i ↦ N i (upper i))
    (fun i ↦ hm i (hupper i).1) (fun i ↦ hm i (hupper i).2) hbudget
    (exists_firing_iff_frozen N b rate ζ X x₀ T hthreshold hI hX)
  exact fun i ↦ congrFun h i

-- Frozen counts without a finite first-hit assumption. For right-continuous, nondecreasing count
-- paths in a one-event envelope, the state-dependent endpoint counts equal the endpoint counts at
-- frozen initial rates. Drivers which never fire are allowed.
--
-- Source: derived here using extended first-hit thresholds and the one-event count comparison.
theorem counts_eq_frozen_of_at_most_one_of_rightContinuous {ι E : Type*} [Fintype ι]
    [AddCommMonoid E] (N : ι → ℝ≥0 → ℕ) (rate : ι → E → ℝ≥0) (ζ : ι → E)
    (X : ℝ≥0 → E) (x₀ : E) (T : ℝ≥0) (upper : ι → ℝ≥0)
    (hm : ∀ i, Monotone (N i)) (hR : ∀ i, IsRightContinuous (N i))
    (hI : ∀ i, IntegrableOn (fun v : ℝ ↦ (rate i (X v.toNNReal) : ℝ)) (Icc 0 (T : ℝ)))
    (hX : ∀ t ∈ Icc 0 T, X t = x₀ + ∑ i, N i (intensityClock (rate i ∘ X) 0 t) • ζ i)
    (hupper : ∀ i, intensityClock (rate i ∘ X) 0 T ≤ upper i ∧ rate i x₀ * T ≤ upper i)
    (hbudget : ∑ i, N i (upper i) ≤ 1) :
    ∀ i, N i (intensityClock (rate i ∘ X) 0 T) = N i (rate i x₀ * T) := by
  let c (i : ι) := intensityClock (rate i ∘ X) 0
  let b (i : ι) := ProbabilityTheory.PoissonProcess.threshold (N i) 1
  have hth (i : ι) (t : ℝ≥0) : 0 < N i t ↔ b i ≤ (t : ℝ≥0∞) :=
    (ProbabilityTheory.PoissonProcess.threshold_le_iff (hm i) (hR i) 1 t).symm
  have he : (∃ i, 0 < N i (c i T)) ↔ ∃ i, 0 < N i (rate i x₀ * T) := by
    simp only [hth]
    apply ProbabilityTheory.exists_clock_threshold_iff_exists_reference
      (c := fun i t ↦ (c i t : ℝ≥0∞))
      (g := fun i t ↦ ((rate i x₀ * t : ℝ≥0) : ℝ≥0∞)) (T := T) (b := b)
    · exact fun i ↦ ENNReal.continuous_coe.comp_continuousOn
        (continuousOn_intensityClock zero_le (hI i))
    · exact fun i _ hs _ ht hst ↦ ENNReal.coe_le_coe.mpr
        (monotoneOn_intensityClock (hI i) hs ht hst)
    · exact fun i _ _ hst ↦ ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left hst zero_le)
    · intro t ht hf i
      apply congrArg (fun a : ℝ≥0 ↦ (a : ℝ≥0∞))
      have hconst : ∀ v ∈ Ioo 0 t, (rate i ∘ X) v = rate i x₀ := by
        intro v hv
        have hz (j : ι) : N j (c j v) = 0 := by
          apply Nat.eq_zero_of_not_pos
          rw [hth]
          exact (hf v ⟨hv.1.le, hv.2⟩ j).not_ge
        change rate i (X v) = rate i x₀
        rw [hX v ⟨hv.1.le, hv.2.le.trans ht.2⟩]
        simp only [c] at hz
        simp only [hz, zero_nsmul, Finset.sum_const_zero, add_zero]
      simpa only [c, tsub_zero] using intensityClock_eq_mul_of_const_on zero_le hconst
  have h := eq_of_le_budget_of_exists_pos_iff (p := fun i ↦ N i (upper i))
    (fun i ↦ hm i (hupper i).1) (fun i ↦ hm i (hupper i).2) hbudget he
  exact fun i ↦ congrFun h i

end ProbabilityTheory.ReactionTimeChange
