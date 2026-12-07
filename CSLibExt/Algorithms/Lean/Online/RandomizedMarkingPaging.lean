/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Online.MarkingPaging
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Randomized marking paging

We model the Marking and Serving rules of Fiat, Karp, Luby, McGeoch, Sleator and Young,
[*Competitive Paging Algorithms*](https://www.cs.ucr.edu/~neal/Fiat91Competitive.pdf),
*Journal of Algorithms* 12(4), 685–699 (1991), Section 3, printed pp. 688–689.

The paper starts with a full, marked cache. Here the rules act on any `MarkState`;
loading with room and missing at zero capacity are the deterministic conventions of
`markStep`. This is a single-request model, not a competitiveness result.
-/

public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Online.RandomizedMarkingPaging

open Cslib.Algorithms.Lean.OfflineCaching Cslib.Algorithms.Lean.Online.MarkingPaging
open scoped ENNReal

variable {α : Type*} [DecidableEq α] {k : ℕ}

/-- The finite set of eligible victims on a full miss: the cached pages unmarked after the
phase check. If all cached pages were marked, every cached page becomes eligible. -/
@[expose] def eligibleVictims (s : MarkState α k) : Finset α :=
  (unmarked s.cache.1 (phaseMarks s.cache.1 s.marked)).toFinset

-- The fallback makes this an eviction rule on every list. A sampled victim is eligible, so its
-- transition never uses the fallback.
@[expose] def pickVictim (v : α) : EvictionRule α where
  pick l := if v ∈ l then some v else EvictionRule.last.pick l
  pick_mem := by
    intro l w h
    by_cases hv : v ∈ l
    · rw [ite_eq_left hv] at h
      rwa [← Option.some.inj h]
    · exact EvictionRule.last.pick_mem (by simpa only [ite_eq_right hv] using h)
  pick_ne_none := by
    intro l hl
    by_cases hv : v ∈ l
    · simp [hv]
    · simpa only [ite_eq_right hv] using EvictionRule.last.pick_ne_none hl

/-- Serve a request `p` from marking state `s`, returning a joint PMF on the cache event and
successor marking state. On a miss with a full cache of positive capacity, each pair consisting
of event `.miss p (some v)` and a successor with cache list `p :: s.cache.1.erase v` and marks
`insert p (phaseMarks s.cache.1 s.marked)`, for some `v ∈ eligibleVictims s`, has mass the inverse
of `(eligibleVictims s).card`. Eligible victims are cached pages unmarked after the phase check,
which clears all marks if all cached pages were marked. Every other pair has mass zero on that
branch. A hit keeps the cache and marks `p`; a miss with room loads and marks `p` without eviction;
a zero-capacity miss leaves the state unchanged. -/
@[expose] noncomputable def randomizedMarkStep (s : MarkState α k) (p : α) :
    PMF (CacheEvent α × MarkState α k) :=
  if h : p ∉ s.cache.1 ∧ k ≤ s.cache.1.length ∧ k ≠ 0 then
    letI : Nonempty (eligibleVictims s) := by
      apply Finset.Nonempty.to_subtype
      exact (List.toFinset_nonempty_iff _).2
        (unmarked_phaseMarks_ne_nil _ (cache_ne_nil_of_full s (Nat.not_lt.mpr h.2.1) h.2.2))
    (PMF.uniformFintype (eligibleVictims s)).map fun v =>
      (markEvent (pickVictim v.1) s p, markStep (pickVictim v.1) s p)
  else
    PMF.pure (markEvent EvictionRule.last s p, markStep EvictionRule.last s p)

private def outcome (R : EvictionRule α) (s : MarkState α k) (p : α) :
    CacheEvent α × MarkState α k :=
  (markEvent R s p, markStep R s p)

/-- A hit is deterministic: the cache event is a hit and `markStep` only marks the page. -/
theorem randomizedMarkStep_of_hit (s : MarkState α k) {p : α} (hp : p ∈ s.cache.1) :
    randomizedMarkStep s p = PMF.pure (.hit p, markStep EvictionRule.last s p) := by
  simp [randomizedMarkStep, hp, markEvent]

/-- A miss with room is deterministic: there is no eviction and `markStep` loads and marks the
requested page. -/
theorem randomizedMarkStep_of_room (s : MarkState α k) {p : α} (hp : p ∉ s.cache.1)
    (hroom : s.cache.1.length < k) :
    randomizedMarkStep s p = PMF.pure (.miss p none, markStep EvictionRule.last s p) := by
  simp [randomizedMarkStep, hp, Nat.not_le.mpr hroom, markEvent, hroom]

/-- At capacity zero, every request deterministically misses, without changing the state. -/
theorem randomizedMarkStep_of_zero (s : MarkState α 0) (p : α) :
    randomizedMarkStep s p = PMF.pure (.miss p none, s) := by
  have hc : s.cache.1 = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero s.cache.2.2)
  simp [randomizedMarkStep, markEvent, markStep, hc]

private theorem outcome_pickVictim (s : MarkState α k) {p : α} (hp : p ∉ s.cache.1)
    (hfull : k ≤ s.cache.1.length) (hk : k ≠ 0) (v : eligibleVictims s) :
    (outcome (pickVictim v.1) s p).1 = .miss p (some v.1) ∧
      (outcome (pickVictim v.1) s p).2.cache.1 = p :: s.cache.1.erase v.1 ∧
      (outcome (pickVictim v.1) s p).2.marked = insert p (phaseMarks s.cache.1 s.marked) := by
  have hv : v.1 ∈ unmarked s.cache.1 (phaseMarks s.cache.1 s.marked) :=
    List.mem_toFinset.mp v.2
  have hroom := Nat.not_lt.mpr hfull
  have hchosen : victim (pickVictim v.1) s hroom hk = v.1 := by
    apply Option.some.inj
    unfold victim
    exact (Option.some_get _).trans (by simp only [pickVictim, ite_eq_left hv])
  simp [outcome, markEvent, markStep, hp, hroom, hk, hchosen]

omit [DecidableEq α] in
private theorem markState_eq {a b : MarkState α k} (hc : a.cache.1 = b.cache.1)
    (hm : a.marked = b.marked) : a = b := by
  have hc' : a.cache = b.cache := Subtype.ext hc
  cases a
  cases b
  cases hc'
  cases hm
  rfl

open scoped Classical in
/-- For a request `p` that misses a full cache of positive capacity in state `s`, the joint mass
of an event and successor state is the inverse of `(eligibleVictims s).card` if there is a victim
`v ∈ eligibleVictims s` such that the event is `.miss p (some v)`, the successor cache list is
`p :: s.cache.1.erase v`, and the successor marks are `insert p (phaseMarks s.cache.1 s.marked)`.
Eligible victims are the cached pages left unmarked after the phase check, which clears all marks
if all cached pages were marked. Every other pair has mass zero. -/
theorem randomizedMarkStep_apply_of_full_miss (s : MarkState α k) {p : α}
    (hp : p ∉ s.cache.1) (hfull : k ≤ s.cache.1.length) (hk : k ≠ 0)
    (o : CacheEvent α × MarkState α k) :
    randomizedMarkStep s p o =
      if ∃ v ∈ eligibleVictims s, o.1 = .miss p (some v) ∧
          o.2.cache.1 = p :: s.cache.1.erase v ∧
          o.2.marked = insert p (phaseMarks s.cache.1 s.marked) then
        ((eligibleVictims s).card : ℝ≥0∞)⁻¹
      else 0 := by
  let f (v : eligibleVictims s) := outcome (pickVictim v.1) s p
  have hf (v : eligibleVictims s) := outcome_pickVictim s hp hfull hk v
  have hinj : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    have he := (hf v).1.symm.trans ((congrArg Prod.fst h).trans (hf w).1)
    simpa using he
  rw [randomizedMarkStep, dite_eq_left ⟨hp, hfull, hk⟩, PMF.map_apply]
  by_cases h : ∃ v ∈ eligibleVictims s, o.1 = .miss p (some v) ∧
      o.2.cache.1 = p :: s.cache.1.erase v ∧ o.2.marked = insert p (phaseMarks s.cache.1 s.marked)
  · rw [ite_eq_left h]
    obtain ⟨v, hv, he, hc, hm⟩ := h
    let w : eligibleVictims s := ⟨v, hv⟩
    have ho : o = f w := Prod.ext (he.trans (hf w).1.symm)
      (markState_eq (hc.trans (hf w).2.1.symm) (hm.trans (hf w).2.2.symm))
    rw [tsum_eq_single w]
    · rw [ite_eq_left (show o = (markEvent (pickVictim w.1) s p,
          markStep (pickVictim w.1) s p) from ho), @PMF.uniformFintype_apply, Fintype.card_coe]
    · intro u hu
      exact ite_eq_right fun heq => hu (hinj (heq.symm.trans ho))
  · rw [ite_eq_right h]
    calc
      _ = ∑' _ : eligibleVictims s, (0 : ℝ≥0∞) := by
        apply tsum_congr
        intro v
        apply ite_eq_right
        intro heq
        have heq' : o = f v := heq
        exact h ⟨v.1, v.2, heq' ▸ (hf v).1, heq' ▸ (hf v).2.1, heq' ▸ (hf v).2.2⟩
      _ = 0 := tsum_zero

/-- The one-request distribution has finite support, even when the page type is infinite. -/
theorem finite_support_randomizedMarkStep (s : MarkState α k) (p : α) :
    (randomizedMarkStep s p).support.Finite := by
  unfold randomizedMarkStep
  split_ifs
  · rw [PMF.support_map]
    exact (Set.toFinite _).image _
  · rw [PMF.support_pure]
    exact Set.finite_singleton _

/-- Each supported outcome serves the given request by a legal transition of `cacheLTS`. -/
theorem randomizedMarkStep_tr (s : MarkState α k) (p : α) {o : CacheEvent α × MarkState α k}
    (ho : o ∈ (randomizedMarkStep s p).support) :
    o.1.request = p ∧ (cacheLTS k).Tr s.cache.1 o.1 o.2.cache.1 := by
  suffices ∃ R : EvictionRule α, outcome R s p = o by
    obtain ⟨R, rfl⟩ := this
    exact ⟨markEvent_request R s p, markStep_tr R s p⟩
  unfold randomizedMarkStep at ho
  split_ifs at ho
  · obtain ⟨v, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
    exact ⟨pickVictim v.1, rfl⟩
  · rw [PMF.support_pure] at ho
    exact ⟨EvictionRule.last, (Set.mem_singleton_iff.mp ho).symm⟩

end Cslib.Algorithms.Lean.Online.RandomizedMarkingPaging
