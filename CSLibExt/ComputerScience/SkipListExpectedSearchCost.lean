/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SkipListSearchCost
public import CSLibExt.Algorithms.Lean.Random.ExpectedCost
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Expected skip-list search cost

`Cslib.Algorithms.Lean.SkipList.expected_search_navigation_cost` proves preservation of
ordered key-value data, correctness of the final equality test, and the one-test expectation
bound. The number of forward hops equals the number of weak records, the entries below
the query at least as tall as every later entry below the query (`heightRecords`).
Navigation time adds the maximum tower height minus one. Independence and geometric tails
bound the expected record count and maximum height by finite reciprocal sums. The
harmonic-sum bound gives the universal constant `16`. All expectations are extended
nonnegative expectations; no integrability assumption is required.

## Main results

- `Cslib.Algorithms.Lean.SkipList.expected_search_navigation_cost`.

## Proof helpers

- `Cslib.Algorithms.Lean.SkipList.withSearchHeights_valid`.
- `Cslib.Algorithms.Lean.SkipList.withSearchHeights_abstraction`.
- `Cslib.Algorithms.Lean.SkipList.equality_expected_overhead`.
- `Cslib.Algorithms.Lean.SkipList.advance_zero_dropWhile`.
- `Cslib.Algorithms.Lean.SkipList.searchWindow_go_append`.
- `Cslib.Algorithms.Lean.SkipList.searchWindow_go_positive`.
- `Cslib.Algorithms.Lean.SkipList.fold_height_acc_le`.
- `Cslib.Algorithms.Lean.SkipList.searchWindow_head_ge`.
- `Cslib.Algorithms.Lean.SkipList.searchWithEquality_correct`.
- `Cslib.Algorithms.Lean.SkipList.weakRecords`.
- `Cslib.Algorithms.Lean.SkipList.advance_go_none_iff`.
- `Cslib.Algorithms.Lean.SkipList.advance_go_some_bounded`.
- `Cslib.Algorithms.Lean.SkipList.advance_bounded`.
- `Cslib.Algorithms.Lean.SkipList.weakRecords_step`.
- `Cslib.Algorithms.Lean.SkipList.searchForwardHops_records`.
- `Cslib.Algorithms.Lean.SkipList.heightRecords`.
- `Cslib.Algorithms.Lean.SkipList.weakRecords_heightRecords`.
- `Cslib.Algorithms.Lean.SkipList.fold_height_le_iff`.
- `Cslib.Algorithms.Lean.SkipList.fold_height_member_le`.
- `Cslib.Algorithms.Lean.SkipList.navigation_records`.
- `Cslib.Algorithms.Lean.SkipList.joint_below`.
- `Cslib.Algorithms.Lean.SkipList.power_tangent`.
- `Cslib.Algorithms.Lean.SkipList.record_sum_bound`.
- `Cslib.Algorithms.Lean.SkipList.record_series_bound`.
- `Cslib.Algorithms.Lean.SkipList.height_exact_succ`.
- `Cslib.Algorithms.Lean.SkipList.record_event_succ`.
- `Cslib.Algorithms.Lean.SkipList.expectENN_indicator`.
- `Cslib.Algorithms.Lean.SkipList.expect_nat_tail`.
- `Cslib.Algorithms.Lean.SkipList.record_probability_bound`.
- `Cslib.Algorithms.Lean.SkipList.expected_heightRecords`.
- `Cslib.Algorithms.Lean.SkipList.geometric_tail_expansion`.
- `Cslib.Algorithms.Lean.SkipList.maximum_series_bound`.
- `Cslib.Algorithms.Lean.SkipList.expected_maximum_height`.
- `Cslib.Algorithms.Lean.SkipList.expected_search_records`.
- `Cslib.Algorithms.Lean.SkipList.reciprocal_sum_log_bound`.
- `Cslib.Algorithms.Lean.SkipList.expected_navigation_log_bound`.

Source: W. Pugh, *Skip Lists: A Probabilistic Alternative to Balanced Trees*, Communications
of the ACM 33(6):668–676, 1990, Figure 2, “Analysis of Expected Search Cost” and
“Number of Comparisons”, DOI: 10.1145/78973.78977.
-/

public section

set_option autoImplicit false

open scoped ENNReal

namespace Cslib.Algorithms.Lean.SkipList

private theorem withSearchHeights_valid {α β : Type*} [LinearOrder α]
    (keys : List (α × β)) (heights : Fin keys.length → ℕ)
    (ordered : keys.Pairwise fun left right => left.1 < right.1)
    (positive : ∀ j, 0 < heights j) : (withSearchHeights keys heights).Valid := by
  constructor
  · rw [withSearchHeights, List.pairwise_ofFn]
    intro i j hij
    exact ordered.rel_get_of_lt hij
  · intro entry member
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp member
    exact positive j

private theorem withSearchHeights_abstraction {α β : Type*}
    (keys : List (α × β)) (heights : Fin keys.length → ℕ) :
    (withSearchHeights keys heights).abstraction = keys := by
  simp [abstraction, withSearchHeights, List.map_ofFn, Function.comp_def]

private theorem equality_expected_overhead {α β : Type*} [LinearOrder α]
    (keys : List (α × β)) (dist : PMF (Fin keys.length → ℕ)) (query : α) :
    TimeM.expectedTime (fun heights => searchWithEquality query
      (withSearchHeights keys heights)) dist ≤
      TimeM.expectedTime (fun heights => searchNavigation query
        (withSearchHeights keys heights)) dist + 1 := by
  change dist.expectENN _ ≤ dist.expectENN _ + 1
  calc
    dist.expectENN _ ≤ dist.expectENN (fun heights =>
        ((searchNavigation query (withSearchHeights keys heights)).time : ℝ≥0∞) + 1) := by
      unfold PMF.expectENN
      refine tsum_le_tsum fun heights => ?_
      have hcost : ((searchWithEquality query (withSearchHeights keys heights)).time : ℝ≥0∞) ≤
          ((searchNavigation query (withSearchHeights keys heights)).time : ℝ≥0∞) + 1 := by
        simp only [searchWithEquality, Nat.cast_add]
        split <;> simp
      exact mul_le_mul le_rfl hcost zero_le zero_le
    _ = dist.expectENN (fun heights =>
        ((searchNavigation query (withSearchHeights keys heights)).time : ℝ≥0∞)) + 1 := by
      change dist.expectENN ((fun heights =>
        ((searchNavigation query (withSearchHeights keys heights)).time : ℝ≥0∞)) +
          (fun _ => (1 : ℝ≥0∞))) = _
      rw [PMF.expectENN_add, PMF.expectENN_const]

private theorem advance_zero_dropWhile {α β : Type*} [LinearOrder α]
    (query : α) (entries : List (Entry α β))
    (positive : ∀ entry ∈ entries, 0 < entry.height) :
    advanceAtLevel query 0 entries =
      entries.dropWhile (fun entry => decide (entry.key < query)) := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
      have hp := positive entry (by simp)
      have ht : ∀ e ∈ entries, 0 < e.height := fun e he => positive e (by simp [he])
      by_cases before : entry.key < query
      · cases hgo : advanceAtLevel.go query 0 entries with
        | none =>
            simpa [advanceAtLevel, advanceAtLevel.go, before, hp, hgo] using ih ht
        | some suffix =>
            simpa [advanceAtLevel, advanceAtLevel.go, before, hp, hgo] using ih ht
      · simp [advanceAtLevel, advanceAtLevel.go, before]

private theorem searchWindow_go_append {α β : Type*} [LinearOrder α]
    (query : α) (first second : List ℕ) (entries : List (Entry α β)) :
    searchWindow.go query (first ++ second) entries =
      searchWindow.go query second (searchWindow.go query first entries) := by
  induction first generalizing entries with
  | nil => rfl
  | cons index indices ih => exact ih (advanceAtLevel query index entries)

private theorem searchWindow_go_positive {α β : Type*} [LinearOrder α]
    (query : α) (indices : List ℕ) (entries : List (Entry α β))
    (positive : ∀ entry ∈ entries, 0 < entry.height) :
    ∀ entry ∈ searchWindow.go query indices entries, 0 < entry.height := by
  induction indices generalizing entries with
  | nil => exact positive
  | cons index indices ih =>
      apply ih
      intro entry member
      exact positive entry ((advanceAtLevel_suffix query index entries).sublist.subset member)

private theorem fold_height_acc_le {α β : Type*} (entries : List (Entry α β)) (acc : ℕ) :
    acc ≤ entries.foldl (fun result entry => max result entry.height) acc := by
  induction entries generalizing acc with
  | nil => exact le_rfl
  | cons entry entries ih => exact (le_max_left acc entry.height).trans (ih _)

private theorem searchWindow_head_ge {α β : Type*} [LinearOrder α]
    (query : α) (list : SkipList α β)
    (positive : ∀ entry ∈ list.entries, 0 < entry.height)
    (entry : Entry α β) (entries : List (Entry α β))
    (window : searchWindow query list = entry :: entries) : query ≤ entry.key := by
  have hp : 0 < list.entries.foldl (fun result entry => max result entry.height) 0 := by
    cases he : list.entries with
    | nil => simp [searchWindow, he, searchWindow.go] at window
    | cons head tail =>
        have hh := positive head (by simp [he])
        rw [List.foldl_cons]
        exact lt_of_lt_of_le hh ((le_max_right 0 head.height).trans (fold_height_acc_le tail _))
  obtain ⟨height, hh⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  have hw :
      (searchWindow.go query ((List.range height).map Nat.succ).reverse list.entries).dropWhile
        (fun e => decide (e.key < query)) = entry :: entries := by
    simpa only [searchWindow, hh, List.range_succ_eq_map, List.reverse_cons,
      searchWindow_go_append, searchWindow.go, advance_zero_dropWhile query _
        (searchWindow_go_positive query _ _ positive)] using window
  have hn := List.head?_dropWhile_not (fun e : Entry α β => decide (e.key < query))
    (searchWindow.go query ((List.range height).map Nat.succ).reverse list.entries)
  rw [hw] at hn
  simpa using hn

private theorem searchWithEquality_correct {α β : Type*} [LinearOrder α]
    (query : α) (list : SkipList α β) (valid : list.Valid) :
    (searchWithEquality query list).ret = lookup query list := by
  have ordered := List.Pairwise.sublist (searchWindow_suffix query list).sublist valid.1
  cases hw : searchWindow query list with
  | nil => simp [searchWithEquality, searchNavigation, lookup, hw]
  | cons entry entries =>
      have hge := searchWindow_head_ge query list valid.2 entry entries hw
      rw [hw, List.pairwise_cons] at ordered
      by_cases he : entry.key = query
      · simp [searchWithEquality, searchNavigation, lookup, hw, he]
      · have ht : (entries.map fun e => (e.key, e.value)).lookup query = none := by
          apply List.lookup_eq_none_iff.mpr
          intro pair member
          obtain ⟨e, hm, rfl⟩ := List.mem_map.mp member
          have hlt := lt_of_le_of_lt hge (ordered.1 e hm)
          simp [ne_of_lt hlt]
        have mismatch : (query == entry.key) = false := by simp [Ne.symm he]
        simp [searchWithEquality, searchNavigation, lookup, hw, he, List.lookup_cons, mismatch, ht]

open scoped Classical in
private noncomputable def weakRecords {α β : Type*} [LinearOrder α] (query : α) :
    List (Entry α β) → ℕ
  | [] => 0
  | entry :: entries => if entry.key < query then
      (if ∀ e ∈ entries.takeWhile (fun e => decide (e.key < query)),
        e.height ≤ entry.height then 1 else 0) + weakRecords query entries else 0

private theorem advance_go_none_iff {α β : Type*} [LinearOrder α]
    (query : α) (index : ℕ) (entries : List (Entry α β)) :
    advanceAtLevel.go query index entries = none ↔
      ∀ e ∈ entries.takeWhile (fun e => decide (e.key < query)), e.height ≤ index := by
  induction entries with
  | nil => simp [advanceAtLevel.go]
  | cons entry entries ih =>
      by_cases before : entry.key < query
      · cases hgo : advanceAtLevel.go query index entries with
        | none =>
            have ht := ih.mp hgo
            have hgoal : entry.height ≤ index →
                ∀ e ∈ entries.takeWhile (fun e => decide (e.key < query)), e.height ≤ index :=
              fun _ => ht
            simpa [advanceAtLevel.go, before, hgo] using hgoal
        | some suffix =>
            have ht : ¬ ∀ e ∈ entries.takeWhile (fun e => decide (e.key < query)),
                e.height ≤ index := by
              intro hn
              rw [ih.mpr hn] at hgo
              contradiction
            simp [advanceAtLevel.go, before, hgo, ht]
      · simp [advanceAtLevel.go, before]

private theorem advance_go_some_bounded {α β : Type*} [LinearOrder α]
    (query : α) (index : ℕ) (entries suffix : List (Entry α β))
    (found : advanceAtLevel.go query index entries = some suffix) :
    ∀ e ∈ suffix.takeWhile (fun e => decide (e.key < query)), e.height ≤ index := by
  induction entries with
  | nil => simp [advanceAtLevel.go] at found
  | cons entry entries ih =>
      by_cases before : entry.key < query
      · cases hgo : advanceAtLevel.go query index entries with
        | none =>
            simp only [advanceAtLevel.go, before, ite_true, hgo] at found
            split at found
            · have heq : entries = suffix := Option.some.inj found
              rw [← heq]
              exact (advance_go_none_iff query index entries).mp hgo
            · contradiction
        | some remaining =>
            simp only [advanceAtLevel.go, before, ite_true, hgo] at found
            cases found
            exact ih hgo
      · simp [advanceAtLevel.go, before] at found

private theorem advance_bounded {α β : Type*} [LinearOrder α]
    (query : α) (index : ℕ) (entries : List (Entry α β)) :
    ∀ e ∈ (advanceAtLevel query index entries).takeWhile (fun e => decide (e.key < query)),
      e.height ≤ index := by
  unfold advanceAtLevel
  cases hgo : advanceAtLevel.go query index entries with
  | none => exact (advance_go_none_iff query index entries).mp hgo
  | some suffix => exact advance_go_some_bounded query index entries suffix hgo

private theorem weakRecords_step {α β : Type*} [LinearOrder α]
    (query : α) (index : ℕ) (entries : List (Entry α β))
    (bounded : ∀ e ∈ entries.takeWhile (fun e => decide (e.key < query)),
      e.height ≤ index + 1) :
    weakRecords query entries =
      ((entries.takeWhile (fun e => decide (e.key < query))).filter
        (fun e => decide (index < e.height))).length +
      weakRecords query (advanceAtLevel query index entries) := by
  classical
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
      by_cases before : entry.key < query
      · have hhead : entry.height ≤ index + 1 := bounded entry (by simp [before])
        have htail : ∀ e ∈ entries.takeWhile (fun e => decide (e.key < query)),
            e.height ≤ index + 1 := fun e he => bounded e (by simp [before, he])
        cases hgo : advanceAtLevel.go query index entries with
        | none =>
            have ht := (advance_go_none_iff query index entries).mp hgo
            have hc : ((entries.takeWhile (fun e => decide (e.key < query))).filter
                (fun e => decide (index < e.height))).length = 0 := by
              have hf : (entries.takeWhile (fun e => decide (e.key < query))).filter
                  (fun e => decide (index < e.height)) = [] := by
                apply List.filter_eq_nil_iff.mpr
                intro e he
                simpa using not_lt.mpr (ht e he)
              rw [hf]
              rfl
            by_cases visible : index < entry.height
            · have hr : ∀ e ∈ entries.takeWhile (fun e => decide (e.key < query)),
                  e.height ≤ entry.height := fun e he => (ht e he).trans (Nat.le_of_lt visible)
              rw [weakRecords, ite_eq_left before, ite_eq_left hr]
              simp [advanceAtLevel, advanceAtLevel.go, before, hgo, visible, hc]
            · simp [advanceAtLevel, advanceAtLevel.go, before, hgo, visible, hc]
        | some suffix =>
            have ht : ¬ ∀ e ∈ entries.takeWhile (fun e => decide (e.key < query)),
                e.height ≤ index := by
              intro hn
              rw [(advance_go_none_iff query index entries).mpr hn] at hgo
              contradiction
            push Not at ht
            obtain ⟨e, he, hhigh⟩ := ht
            by_cases visible : index < entry.height
            · have hr : ∀ e ∈ entries.takeWhile (fun e => decide (e.key < query)),
                  e.height ≤ entry.height := by
                intro e he
                have hh := htail e he
                omega
              rw [weakRecords, ite_eq_left before, ite_eq_left hr]
              simpa [before, advanceAtLevel, advanceAtLevel.go, hgo, visible,
                Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using ih htail
            · have hr : ¬ ∀ e ∈ entries.takeWhile (fun e => decide (e.key < query)),
                  e.height ≤ entry.height := by
                intro hn
                have hh := hn e he
                omega
              rw [weakRecords, ite_eq_left before, ite_eq_right hr]
              simpa [before, advanceAtLevel, advanceAtLevel.go, hgo, visible] using ih htail
      · simp [weakRecords, advanceAtLevel, advanceAtLevel.go, before]

private theorem searchForwardHops_records {α β : Type*} [LinearOrder α]
    (query : α) (height : ℕ) (entries : List (Entry α β))
    (positive : ∀ e ∈ entries, 0 < e.height)
    (bounded : ∀ e ∈ entries.takeWhile (fun e => decide (e.key < query)), e.height ≤ height) :
    searchForwardHops query (List.range height).reverse entries = weakRecords query entries := by
  induction height generalizing entries with
  | zero =>
      cases entries with
      | nil => rfl
      | cons entry entries =>
          have hn : ¬ entry.key < query := by
            intro before
            have hh := bounded entry (by simp [before])
            have hp := positive entry (by simp)
            omega
          simp [searchForwardHops, weakRecords, hn]
  | succ height ih =>
      have hp : ∀ e ∈ advanceAtLevel query height entries, 0 < e.height :=
        fun e he => positive e ((advanceAtLevel_suffix query height entries).sublist.subset he)
      rw [List.range_succ, List.reverse_append]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
        searchForwardHops]
      rw [ih _ hp (advance_bounded query height entries)]
      exact (weakRecords_step query height entries bounded).symm

open scoped Classical in
private noncomputable def heightRecords : List ℕ → ℕ
  | [] => 0
  | height :: heights => (if ∀ h ∈ heights, h ≤ height then 1 else 0) + heightRecords heights

private theorem weakRecords_heightRecords {α β : Type*} [LinearOrder α]
    (query : α) (entries : List (Entry α β)) : weakRecords query entries =
      heightRecords ((entries.takeWhile (fun e => decide (e.key < query))).map Entry.height) := by
  classical
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
      by_cases before : entry.key < query
      · simpa [weakRecords, heightRecords, before, List.mem_map] using ih
      · simp [weakRecords, heightRecords, before]

private theorem fold_height_le_iff {α β : Type*} (entries : List (Entry α β)) (acc bound : ℕ) :
    entries.foldl (fun result entry => max result entry.height) acc ≤ bound ↔
      acc ≤ bound ∧ ∀ e ∈ entries, e.height ≤ bound := by
  induction entries generalizing acc with
  | nil => simp
  | cons entry entries ih => simp [ih, max_le_iff, and_assoc]

private theorem fold_height_member_le {α β : Type*} (entries : List (Entry α β))
    (acc : ℕ) : ∀ e ∈ entries, e.height ≤ entries.foldl
      (fun result entry => max result entry.height) acc := by
  exact ((fold_height_le_iff entries acc _).mp le_rfl).2

private theorem navigation_records {α β : Type*} [LinearOrder α]
    (query : α) (list : SkipList α β) (positive : ∀ e ∈ list.entries, 0 < e.height) :
    (searchNavigation query list).time = heightRecords
      ((list.entries.takeWhile (fun e => decide (e.key < query))).map Entry.height) +
      (list.entries.foldl (fun result entry => max result entry.height) 0 - 1) := by
  rw [searchNavigation, searchForwardHops_records query _ _ positive]
  · rw [weakRecords_heightRecords]
  · intro e he
    exact fold_height_member_le _ 0 e ((List.takeWhile_sublist _).subset he)

private theorem joint_below (n : ℕ) (dist : PMF (Fin n → ℕ))
    (independent : ProbabilityTheory.iIndepFun (fun j heights => heights j) dist.toMeasure)
    (geometric : ∀ (j : Fin n) (i : ℕ), 1 ≤ i →
      dist.toMeasure {heights | i ≤ heights j} = ((2 : ℝ≥0∞)⁻¹) ^ (i - 1))
    (s : Finset (Fin n)) (i : ℕ) (hi : 1 ≤ i) :
    dist.toMeasure {heights | ∀ j ∈ s, heights j < i} =
      (1 - ((2 : ℝ≥0∞)⁻¹) ^ (i - 1)) ^ s.card := by
  have hcoord : ∀ j : Fin n, dist.toMeasure {heights | heights j < i} =
      1 - ((2 : ℝ≥0∞)⁻¹) ^ (i - 1) := by
    intro j
    have hset : {heights : Fin n → ℕ | heights j < i} = {heights | i ≤ heights j}ᶜ := by
      ext heights
      simp
    rw [hset, MeasureTheory.measure_compl, geometric j i hi]
    · simp
    · exact measurableSet_Ici.preimage (measurable_pi_apply j)
    · exact MeasureTheory.measure_ne_top _ _
  have hset : {heights : Fin n → ℕ | ∀ j ∈ s, heights j < i} =
      ⋂ j ∈ s, (fun heights => heights j) ⁻¹' Set.Iio i := by
    ext heights
    simp
  rw [hset, independent.measure_inter_preimage_eq_mul s
    (fun j _ => measurableSet_Iio)]
  simp only [Set.preimage, Set.mem_Iio, hcoord, Finset.prod_const]

private theorem power_tangent (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (m : ℕ) :
    a ^ (m + 1) + (m + 1 : ℝ) * (b - a) * a ^ m ≤ b ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hb : 0 ≤ b := ha.trans hab
      have hh := mul_le_mul_of_nonneg_left ih hb
      have hn : 0 ≤ (m + 1 : ℝ) * (b - a) ^ 2 * a ^ m :=
        mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (pow_nonneg ha _)
      simp only [pow_succ, Nat.cast_add, Nat.cast_one] at ih hh hn ⊢
      nlinarith

private theorem record_sum_bound (m N : ℕ) :
    (m + 1 : ℝ) * ∑ i ∈ Finset.range N,
      (1 / 2 : ℝ) ^ (i + 1) * (1 - (1 / 2 : ℝ) ^ (i + 1)) ^ m ≤ 2 := by
  have hstep (i : ℕ) :
      (m + 1 : ℝ) * ((1 / 2 : ℝ) ^ (i + 1) * (1 - (1 / 2 : ℝ) ^ (i + 1)) ^ m) ≤
      2 * ((1 - (1 / 2 : ℝ) ^ (i + 2)) ^ (m + 1) -
        (1 - (1 / 2 : ℝ) ^ (i + 1)) ^ (m + 1)) := by
    have hp : 0 ≤ (1 / 2 : ℝ) ^ (i + 1) := by positivity
    have hle : (1 / 2 : ℝ) ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hr : (1 / 2 : ℝ) ^ (i + 2) = (1 / 2 : ℝ) ^ (i + 1) / 2 := by
      rw [show i + 2 = (i + 1) + 1 by omega, pow_succ]
      ring
    have h := power_tangent (1 - (1 / 2 : ℝ) ^ (i + 1))
      (1 - (1 / 2 : ℝ) ^ (i + 1) / 2) (by linarith) (by linarith) m
    rw [hr]
    nlinarith
  calc
    _ = ∑ i ∈ Finset.range N, (m + 1 : ℝ) *
        ((1 / 2 : ℝ) ^ (i + 1) * (1 - (1 / 2 : ℝ) ^ (i + 1)) ^ m) := by
      rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.range N, 2 * ((1 - (1 / 2 : ℝ) ^ (i + 2)) ^ (m + 1) -
        (1 - (1 / 2 : ℝ) ^ (i + 1)) ^ (m + 1)) := Finset.sum_le_sum fun i _ => hstep i
    _ = 2 * ((1 - (1 / 2 : ℝ) ^ (N + 1)) ^ (m + 1) -
        (1 - (1 / 2 : ℝ) ^ 1) ^ (m + 1)) := by
      rw [← Finset.mul_sum]
      simpa only [Nat.add_assoc, Nat.reduceAdd] using congrArg (fun x : ℝ => 2 * x)
        (Finset.sum_range_sub (fun i => (1 - (1 / 2 : ℝ) ^ (i + 1)) ^ (m + 1)) N)
    _ ≤ 2 := by
      have hN : (1 - (1 / 2 : ℝ) ^ (N + 1)) ^ (m + 1) ≤ 1 := by
        apply pow_le_one₀
        · have hpow : (1 / 2 : ℝ) ^ (N + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith
        · have hpow : 0 ≤ (1 / 2 : ℝ) ^ (N + 1) := by positivity
          linarith
      have h0 : 0 ≤ (1 - (1 / 2 : ℝ) ^ 1) ^ (m + 1) := by positivity
      linarith

private theorem record_series_bound (m : ℕ) :
    ∑' i : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (i + 1) *
      (1 - ((2 : ℝ≥0∞)⁻¹) ^ (i + 1)) ^ m ≤ 2 / (m + 1 : ℝ≥0∞) := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro N
  have hreal : (∑ i ∈ Finset.range N,
      (1 / 2 : ℝ) ^ (i + 1) * (1 - (1 / 2 : ℝ) ^ (i + 1)) ^ m) ≤ 2 / (m + 1 : ℝ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [mul_comm] using record_sum_bound m N
  have hterms (i : ℕ) : 0 ≤ (1 / 2 : ℝ) ^ (i + 1) *
      (1 - (1 / 2 : ℝ) ^ (i + 1)) ^ m := by
    have hpow : (1 / 2 : ℝ) ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    positivity
  have h := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hterms i),
    ENNReal.ofReal_div_of_pos (by positivity)] at h
  have hterm (i : ℕ) : ENNReal.ofReal ((1 / 2 : ℝ) ^ (i + 1) *
      (1 - (1 / 2 : ℝ) ^ (i + 1)) ^ m) =
      ((2 : ℝ≥0∞)⁻¹) ^ (i + 1) * (1 - ((2 : ℝ≥0∞)⁻¹) ^ (i + 1)) ^ m := by
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by
        have hpow : (1 / 2 : ℝ) ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith), ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_pow (by positivity)]
    rw [hhalf, ENNReal.ofReal_one]
  rw [ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one, ENNReal.ofReal_natCast,
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at h
  simpa only [hterm] using h

private theorem height_exact_succ (n : ℕ) (dist : PMF (Fin n → ℕ))
    (geometric : ∀ (j : Fin n) (i : ℕ), 1 ≤ i →
      dist.toMeasure {heights | i ≤ heights j} = ((2 : ℝ≥0∞)⁻¹) ^ (i - 1))
    (j : Fin n) (i : ℕ) :
    dist.toMeasure {heights | heights j = i + 1} = ((2 : ℝ≥0∞)⁻¹) ^ (i + 1) := by
  have hset : {heights : Fin n → ℕ | heights j = i + 1} =
      {heights | i + 1 ≤ heights j} \ {heights | i + 2 ≤ heights j} := by
    ext heights
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
    omega
  rw [hset, MeasureTheory.measure_sdiff]
  · rw [geometric j (i + 1) (by omega), geometric j (i + 2) (by omega)]
    rw [Nat.add_sub_cancel_right, show i + 2 - 1 = i + 1 by omega]
    have hsum : ((2 : ℝ≥0∞)⁻¹) ^ i = ((2 : ℝ≥0∞)⁻¹) ^ (i + 1) +
        ((2 : ℝ≥0∞)⁻¹) ^ (i + 1) := by
      rw [pow_succ, ← mul_add]
      have htwo : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
        rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      rw [htwo, mul_one]
    rw [hsum, ENNReal.add_sub_cancel_right]
    exact ENNReal.pow_ne_top (by norm_num)
  · intro heights hh
    exact Nat.le_trans (by omega) hh
  · exact (measurableSet_Ici.preimage (measurable_pi_apply j)).nullMeasurableSet
  · exact MeasureTheory.measure_ne_top _ _

private theorem record_event_succ (n : ℕ) (dist : PMF (Fin n → ℕ))
    (independent : ProbabilityTheory.iIndepFun (fun j heights => heights j) dist.toMeasure)
    (geometric : ∀ (j : Fin n) (i : ℕ), 1 ≤ i →
      dist.toMeasure {heights | i ≤ heights j} = ((2 : ℝ≥0∞)⁻¹) ^ (i - 1))
    (j : Fin n) (s : Finset (Fin n)) (hnot : j ∉ s) (i : ℕ) :
    dist.toMeasure {heights | heights j = i + 1 ∧ ∀ k ∈ s, heights k ≤ heights j} =
      ((2 : ℝ≥0∞)⁻¹) ^ (i + 1) * (1 - ((2 : ℝ≥0∞)⁻¹) ^ (i + 1)) ^ s.card := by
  classical
  have hd : Disjoint ({j} : Finset (Fin n)) s := by simpa using hnot
  have hb := ProbabilityTheory.iIndepFun.indepFun_finset {j} s hd independent
    (fun k => measurable_pi_apply k)
  have hc := hb.comp (φ := fun a : ({j} : Finset (Fin n)) → ℕ => a ⟨j, by simp⟩)
    (ψ := fun a : s → ℕ => decide (∀ k : s, a k ≤ i + 1))
    (measurable_of_countable _) (measurable_of_countable _)
  have hm := hc.measure_inter_preimage_eq_mul {i + 1} {true}
    (MeasurableSet.singleton _) (MeasurableSet.singleton _)
  have hset : {heights : Fin n → ℕ | heights j = i + 1 ∧ ∀ k ∈ s, heights k ≤ heights j} =
      {heights | heights j = i + 1} ∩ {heights | ∀ k ∈ s, heights k ≤ i + 1} := by
    ext heights
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor <;> rintro ⟨h, htail⟩ <;> refine ⟨h, ?_⟩
    · simpa only [h] using htail
    · simpa only [h] using htail
  rw [hset]
  have heq : dist.toMeasure ({heights | heights j = i + 1} ∩
      {heights | ∀ k ∈ s, heights k ≤ i + 1}) =
      dist.toMeasure {heights | heights j = i + 1} *
        dist.toMeasure {heights | ∀ k ∈ s, heights k ≤ i + 1} := by
    simpa only [Function.comp_def, Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq,
      Subtype.forall] using hm
  rw [heq, height_exact_succ n dist geometric j i]
  congr 1
  have ht := joint_below n dist independent geometric s (i + 2) (by omega)
  simpa only [Nat.lt_add_one_iff, show i + 2 = (i + 1) + 1 by omega,
    Nat.add_sub_cancel_right] using ht

private theorem expectENN_indicator (n : ℕ) (dist : PMF (Fin n → ℕ))
    (p : (Fin n → ℕ) → Prop) [DecidablePred p] :
    dist.expectENN (fun heights => if p heights then 1 else 0) =
      dist.toMeasure {heights | p heights} := by
  classical
  rw [PMF.expectENN, PMF.toMeasure_apply dist (Set.to_countable _).measurableSet]
  apply tsum_congr
  intro heights
  by_cases hp : p heights <;> simp [Set.indicator, hp]

private theorem expect_nat_tail (n : ℕ) (dist : PMF (Fin n → ℕ))
    (cost : (Fin n → ℕ) → ℕ) :
    dist.expectENN (fun heights => (cost heights : ℝ≥0∞)) =
      ∑' i : ℕ, dist.toMeasure {heights | i < cost heights} := by
  classical
  have hcast (heights : Fin n → ℕ) : (cost heights : ℝ≥0∞) =
      ∑' i : ℕ, if i < cost heights then 1 else 0 := by
    rw [tsum_eq_sum (s := Finset.range (cost heights))]
    · calc
        (cost heights : ℝ≥0∞) = ∑ _ ∈ Finset.range (cost heights), (1 : ℝ≥0∞) := by simp
        _ = ∑ i ∈ Finset.range (cost heights), if i < cost heights then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [ite_eq_left (Finset.mem_range.mp hi)]
    · intro i hi
      simp only [Finset.mem_range, not_lt] at hi
      simp [not_lt.mpr hi]
  simp only [PMF.expectENN, hcast, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  apply tsum_congr
  intro i
  rw [PMF.toMeasure_apply dist (Set.to_countable _).measurableSet]
  apply tsum_congr
  intro heights
  by_cases hi : i < cost heights <;> simp [Set.indicator, hi]

open scoped Classical in
private theorem record_probability_bound (n : ℕ) (dist : PMF (Fin n → ℕ))
    (independent : ProbabilityTheory.iIndepFun (fun j heights => heights j) dist.toMeasure)
    (geometric : ∀ (j : Fin n) (i : ℕ), 1 ≤ i →
      dist.toMeasure {heights | i ≤ heights j} = ((2 : ℝ≥0∞)⁻¹) ^ (i - 1))
    (j : Fin n) (s : Finset (Fin n)) (hnot : j ∉ s) :
    dist.expectENN (fun heights => if ∀ k ∈ s, heights k ≤ heights j then 1 else 0) ≤
      2 / (s.card + 1 : ℝ≥0∞) := by
  let events (i : ℕ) : Set (Fin n → ℕ) :=
    {heights | heights j = i ∧ ∀ k ∈ s, heights k ≤ heights j}
  have hU : {heights : Fin n → ℕ | ∀ k ∈ s, heights k ≤ heights j} = ⋃ i, events i := by
    ext heights
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, events]
    constructor
    · intro h
      exact ⟨heights j, rfl, h⟩
    · rintro ⟨i, _, h⟩
      exact h
  have hd : Pairwise (Function.onFun Disjoint events) := by
    intro i l hil
    apply Set.disjoint_left.mpr
    intro heights hi hl
    exact hil (hi.1.symm.trans hl.1)
  have hm (i : ℕ) : MeasurableSet (events i) := (Set.to_countable _).measurableSet
  have hp0 : dist.toMeasure {heights | heights j = 0} = 0 := by
    have hset : {heights : Fin n → ℕ | heights j = 0} = {heights | 1 ≤ heights j}ᶜ := by
      ext heights
      simp
    rw [hset, MeasureTheory.measure_compl]
    · simp [geometric j 1 (by omega)]
    · exact measurableSet_Ici.preimage (measurable_pi_apply j)
    · exact MeasureTheory.measure_ne_top _ _
  have hz : dist.toMeasure (events 0) = 0 :=
    MeasureTheory.measure_mono_null (fun heights h => h.1) hp0
  calc
    dist.expectENN (fun heights => if ∀ k ∈ s, heights k ≤ heights j then 1 else 0) =
        dist.toMeasure {heights | ∀ k ∈ s, heights k ≤ heights j} :=
      expectENN_indicator n dist _
    _ = ∑' i : ℕ, dist.toMeasure (events i) := by rw [hU, MeasureTheory.measure_iUnion hd hm]
    _ = ∑' i : ℕ, dist.toMeasure (events (i + 1)) := by
      have hs : HasSum (fun i : ℕ => dist.toMeasure (events (i + 1)))
          (∑' i : ℕ, dist.toMeasure (events (i + 1))) := CompleteLattice.summable.hasSum
      have hshift := (HasSum.zero_add (f := fun i : ℕ => dist.toMeasure (events i)) hs).tsum_eq
      simpa only [hz, zero_add] using hshift
    _ = ∑' i : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (i + 1) *
        (1 - ((2 : ℝ≥0∞)⁻¹) ^ (i + 1)) ^ s.card := by
      apply tsum_congr
      intro i
      exact record_event_succ n dist independent geometric j s hnot i
    _ ≤ 2 / (s.card + 1 : ℝ≥0∞) := record_series_bound s.card

private theorem expected_heightRecords (n : ℕ) (dist : PMF (Fin n → ℕ))
    (independent : ProbabilityTheory.iIndepFun (fun j heights => heights j) dist.toMeasure)
    (geometric : ∀ (j : Fin n) (i : ℕ), 1 ≤ i →
      dist.toMeasure {heights | i ≤ heights j} = ((2 : ℝ≥0∞)⁻¹) ^ (i - 1))
    (indices : List (Fin n)) (nodup : indices.Nodup) :
    dist.expectENN (fun heights => (heightRecords (indices.map heights) : ℝ≥0∞)) ≤
      ∑ r ∈ Finset.range indices.length, 2 / (r + 1 : ℝ≥0∞) := by
  classical
  induction indices with
  | nil => simp [heightRecords, PMF.expectENN_const]
  | cons j indices ih =>
      rw [List.nodup_cons] at nodup
      have hnot : j ∉ indices.toFinset := by simpa using nodup.1
      have hprob := record_probability_bound n dist independent geometric j indices.toFinset hnot
      rw [List.toFinset_card_of_nodup nodup.2] at hprob
      have hrec (heights : Fin n → ℕ) :
          (heightRecords ((j :: indices).map heights) : ℝ≥0∞) =
          (if ∀ k ∈ indices.toFinset, heights k ≤ heights j then 1 else 0) +
            (heightRecords (indices.map heights) : ℝ≥0∞) := by
        simp only [List.map_cons, heightRecords, Nat.cast_add]
        have hc : (∀ h ∈ indices.map heights, h ≤ heights j) ↔
            (∀ k ∈ indices.toFinset, heights k ≤ heights j) := by simp [List.mem_map]
        by_cases hs : ∀ k ∈ indices.toFinset, heights k ≤ heights j
        · simp only [ite_eq_left (hc.mpr hs), ite_eq_left hs, Nat.cast_one]
        · simp only [ite_eq_right (mt hc.mp hs), ite_eq_right hs, Nat.cast_zero]
      have heq : (fun heights => (heightRecords ((j :: indices).map heights) : ℝ≥0∞)) =
          (fun heights => if ∀ k ∈ indices.toFinset, heights k ≤ heights j then 1 else 0) +
            (fun heights => (heightRecords (indices.map heights) : ℝ≥0∞)) := funext hrec
      rw [heq, PMF.expectENN_add]
      calc
        _ ≤ 2 / (indices.length + 1 : ℝ≥0∞) +
            ∑ r ∈ Finset.range indices.length, 2 / (r + 1 : ℝ≥0∞) :=
          add_le_add hprob (ih nodup.2)
        _ = ∑ r ∈ Finset.range (j :: indices).length, 2 / (r + 1 : ℝ≥0∞) := by
          rw [List.length_cons, Finset.sum_range_succ, add_comm]

private theorem geometric_tail_expansion (n i : ℕ) :
    1 - (1 - ((2 : ℝ≥0∞)⁻¹) ^ i) ^ n =
      ∑ r ∈ Finset.range n, ((2 : ℝ≥0∞)⁻¹) ^ i *
        (1 - ((2 : ℝ≥0∞)⁻¹) ^ i) ^ r := by
  have hp : 0 ≤ (1 / 2 : ℝ) ^ i := by positivity
  have hb : 0 ≤ 1 - (1 / 2 : ℝ) ^ i := by
    have hle : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hreal : 1 - (1 - (1 / 2 : ℝ) ^ i) ^ n =
      ∑ r ∈ Finset.range n, (1 / 2 : ℝ) ^ i * (1 - (1 / 2 : ℝ) ^ i) ^ r := by
    simpa only [sub_sub_cancel, Finset.sum_mul, Finset.mul_sum, mul_comm] using
      (geom_sum_mul_neg (1 - (1 / 2 : ℝ) ^ i) n).symm
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hpcast : ENNReal.ofReal ((1 / 2 : ℝ) ^ i) = ((2 : ℝ≥0∞)⁻¹) ^ i := by
    rw [ENNReal.ofReal_pow (by positivity), hhalf]
  have hbcast : ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ i) = 1 - ((2 : ℝ≥0∞)⁻¹) ^ i := by
    rw [ENNReal.ofReal_sub 1 hp, hpcast, ENNReal.ofReal_one]
  have ht (r : ℕ) : ENNReal.ofReal ((1 / 2 : ℝ) ^ i * (1 - (1 / 2 : ℝ) ^ i) ^ r) =
      ((2 : ℝ≥0∞)⁻¹) ^ i * (1 - ((2 : ℝ≥0∞)⁻¹) ^ i) ^ r := by
    rw [ENNReal.ofReal_mul hp, ENNReal.ofReal_pow hb, hpcast, hbcast]
  have h := congrArg ENNReal.ofReal hreal
  rw [ENNReal.ofReal_sub 1 (pow_nonneg hb n), ENNReal.ofReal_one,
    ENNReal.ofReal_pow hb, hbcast,
    ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg hp (pow_nonneg hb r))] at h
  simpa only [ht] using h

private theorem maximum_series_bound (n : ℕ) :
    (∑' i : ℕ, (1 - (1 - ((2 : ℝ≥0∞)⁻¹) ^ i) ^ n)) ≤
      1 + ∑ r ∈ Finset.range n, 2 / (r + 1 : ℝ≥0∞) := by
  simp_rw [geometric_tail_expansion]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  have hterm (r : ℕ) : (∑' i : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ i *
      (1 - ((2 : ℝ≥0∞)⁻¹) ^ i) ^ r) ≤
      (if r = 0 then 1 else 0) + 2 / (r + 1 : ℝ≥0∞) := by
    have hs : HasSum (fun i : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ (i + 1) *
        (1 - ((2 : ℝ≥0∞)⁻¹) ^ (i + 1)) ^ r)
        (∑' i : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (i + 1) *
          (1 - ((2 : ℝ≥0∞)⁻¹) ^ (i + 1)) ^ r) := CompleteLattice.summable.hasSum
    rw [(HasSum.zero_add (f := fun i : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ i *
      (1 - ((2 : ℝ≥0∞)⁻¹) ^ i) ^ r) hs).tsum_eq]
    have hz : ((2 : ℝ≥0∞)⁻¹) ^ 0 * (1 - ((2 : ℝ≥0∞)⁻¹) ^ 0) ^ r =
        if r = 0 then 1 else 0 := by cases r <;> simp
    rw [hz]
    exact add_le_add le_rfl (record_series_bound r)
  calc
    _ ≤ ∑ r ∈ Finset.range n, ((if r = 0 then 1 else 0) + 2 / (r + 1 : ℝ≥0∞)) :=
      Finset.sum_le_sum fun r _ => hterm r
    _ = (∑ r ∈ Finset.range n, if r = 0 then (1 : ℝ≥0∞) else 0) +
        ∑ r ∈ Finset.range n, 2 / (r + 1 : ℝ≥0∞) := Finset.sum_add_distrib
    _ ≤ 1 + ∑ r ∈ Finset.range n, 2 / (r + 1 : ℝ≥0∞) := by
      have hz : (∑ r ∈ Finset.range n, if r = 0 then (1 : ℝ≥0∞) else 0) ≤ 1 := by
        by_cases hn : 0 < n <;> simp [hn]
      exact add_le_add hz le_rfl

private theorem expected_maximum_height {α β : Type*} (keys : List (α × β))
    (dist : PMF (Fin keys.length → ℕ))
    (independent : ProbabilityTheory.iIndepFun (fun j heights => heights j) dist.toMeasure)
    (geometric : ∀ (j : Fin keys.length) (i : ℕ), 1 ≤ i →
      dist.toMeasure {heights | i ≤ heights j} = ((2 : ℝ≥0∞)⁻¹) ^ (i - 1)) :
    dist.expectENN (fun heights => (((withSearchHeights keys heights).entries.foldl
      (fun result entry => max result entry.height) 0 : ℕ) : ℝ≥0∞)) ≤
      1 + ∑ r ∈ Finset.range keys.length, 2 / (r + 1 : ℝ≥0∞) := by
  rw [expect_nat_tail keys.length dist]
  have hm (i : ℕ) : dist.toMeasure {heights | i < (withSearchHeights keys heights).entries.foldl
      (fun result entry => max result entry.height) 0} =
      1 - (1 - ((2 : ℝ≥0∞)⁻¹) ^ i) ^ keys.length := by
    have hfold (heights : Fin keys.length → ℕ) :
        (withSearchHeights keys heights).entries.foldl
          (fun result entry => max result entry.height) 0 ≤ i ↔
          ∀ j, heights j ≤ i := by
      rw [fold_height_le_iff]
      simp [withSearchHeights, List.mem_ofFn]
    have hset : {heights | i < (withSearchHeights keys heights).entries.foldl
        (fun result entry => max result entry.height) 0} =
        {heights | ∀ j, heights j < i + 1}ᶜ := by
      ext heights
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Nat.lt_add_one_iff]
      rw [← hfold, not_le]
    have hbelow : dist.toMeasure {heights | ∀ j, heights j < i + 1} =
        (1 - ((2 : ℝ≥0∞)⁻¹) ^ i) ^ keys.length := by
      simpa only [Finset.mem_univ, forall_const, Nat.add_sub_cancel_right,
        Finset.card_univ, Fintype.card_fin] using
        joint_below keys.length dist independent geometric Finset.univ (i + 1) (by omega)
    rw [hset, MeasureTheory.measure_compl]
    · rw [hbelow, MeasureTheory.measure_univ]
    · exact (Set.to_countable _).measurableSet
    · exact MeasureTheory.measure_ne_top _ _
  simpa only [hm] using maximum_series_bound keys.length

private theorem expected_search_records {α β : Type*} [LinearOrder α]
    (keys : List (α × β)) (dist : PMF (Fin keys.length → ℕ))
    (independent : ProbabilityTheory.iIndepFun (fun j heights => heights j) dist.toMeasure)
    (geometric : ∀ (j : Fin keys.length) (i : ℕ), 1 ≤ i →
      dist.toMeasure {heights | i ≤ heights j} = ((2 : ℝ≥0∞)⁻¹) ^ (i - 1))
    (query : α) : dist.expectENN (fun heights => (heightRecords
      (((withSearchHeights keys heights).entries.takeWhile (fun e => decide (e.key < query))).map
        Entry.height) : ℝ≥0∞)) ≤
      ∑ r ∈ Finset.range keys.length, 2 / (r + 1 : ℝ≥0∞) := by
  let indices := (List.finRange keys.length).takeWhile (fun j => decide ((keys.get j).1 < query))
  have hentries (heights : Fin keys.length → ℕ) :
      (((withSearchHeights keys heights).entries.takeWhile (fun e => decide (e.key < query))).map
        Entry.height) = indices.map heights := by
    simp [withSearchHeights, List.ofFn_eq_map, List.takeWhile_map, List.map_map,
      Function.comp_def, indices]
  have hn : indices.Nodup := (List.takeWhile_sublist _).nodup (List.nodup_finRange _)
  have hl : indices.length ≤ keys.length := by
    have hsub : indices.Sublist (List.finRange keys.length) := List.takeWhile_sublist _
    simpa only [List.length_finRange] using hsub.length_le
  have hb := expected_heightRecords keys.length dist independent geometric indices hn
  simp only [hentries]
  exact hb.trans (Finset.sum_le_sum_of_subset (Finset.range_mono hl))

private theorem reciprocal_sum_log_bound (n : ℕ) (nonempty : 1 ≤ n) :
    (∑ r ∈ Finset.range n, 2 / (r + 1 : ℝ≥0∞)) +
      (1 + ∑ r ∈ Finset.range n, 2 / (r + 1 : ℝ≥0∞)) ≤
        ENNReal.ofReal (16 * Real.log ((n : ℝ) + 1)) := by
  have hS : (∑ r ∈ Finset.range n, (2 : ℝ) / (r + 1 : ℝ)) = 2 * (harmonic n : ℝ) := by
    rw [harmonic, Rat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    simp [Rat.cast_inv, div_eq_mul_inv]
  have hSn : 0 ≤ ∑ r ∈ Finset.range n, (2 : ℝ) / (r + 1 : ℝ) := by
    apply Finset.sum_nonneg
    intro r _
    positivity
  have hcast : (∑ r ∈ Finset.range n, 2 / (r + 1 : ℝ≥0∞)) =
      ENNReal.ofReal (∑ r ∈ Finset.range n, (2 : ℝ) / (r + 1 : ℝ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => by positivity)]
    apply Finset.sum_congr rfl
    intro r _
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (Nat.cast_nonneg r) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  have hreal : (∑ r ∈ Finset.range n, (2 : ℝ) / (r + 1 : ℝ)) +
      (1 + ∑ r ∈ Finset.range n, (2 : ℝ) / (r + 1 : ℝ)) ≤
        16 * Real.log ((n : ℝ) + 1) := by
    rw [hS]
    have hh := harmonic_le_one_add_log n
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast nonempty
    have hlow : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num at h
      exact h
    have htwo : Real.log 2 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hmono : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    nlinarith
  rw [hcast]
  calc
    _ = ENNReal.ofReal ((∑ r ∈ Finset.range n, (2 : ℝ) / (r + 1 : ℝ)) +
        (1 + ∑ r ∈ Finset.range n, (2 : ℝ) / (r + 1 : ℝ))) := by
      rw [ENNReal.ofReal_add hSn (add_nonneg zero_le_one hSn),
        ENNReal.ofReal_add zero_le_one hSn, ENNReal.ofReal_one]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

private theorem expected_navigation_log_bound {α β : Type*} [LinearOrder α]
    (keys : List (α × β)) (nonempty : 1 ≤ keys.length)
    (ordered : keys.Pairwise fun left right => left.1 < right.1)
    (dist : PMF (Fin keys.length → ℕ))
    (positive : ∀ heights ∈ dist.support, ∀ j, 0 < heights j)
    (independent : ProbabilityTheory.iIndepFun (fun j heights => heights j) dist.toMeasure)
    (geometric : ∀ (j : Fin keys.length) (i : ℕ), 1 ≤ i →
      dist.toMeasure {heights | i ≤ heights j} = ((2 : ℝ≥0∞)⁻¹) ^ (i - 1))
    (query : α) : TimeM.expectedTime (fun heights => searchNavigation query
      (withSearchHeights keys heights)) dist ≤
      ENNReal.ofReal (16 * Real.log ((keys.length : ℝ) + 1)) := by
  change dist.expectENN _ ≤ _
  calc
    dist.expectENN _ ≤ dist.expectENN (fun heights => (heightRecords
        (((withSearchHeights keys heights).entries.takeWhile (fun e => decide (e.key < query))).map
          Entry.height) : ℝ≥0∞) + (((withSearchHeights keys heights).entries.foldl
            (fun result entry => max result entry.height) 0 : ℕ) : ℝ≥0∞)) := by
      unfold PMF.expectENN
      apply tsum_le_tsum
      intro heights
      change dist heights *
        ((searchNavigation query (withSearchHeights keys heights)).time : ℝ≥0∞) ≤
        dist heights * ((heightRecords (((withSearchHeights keys heights).entries.takeWhile
          (fun e => decide (e.key < query))).map Entry.height) : ℝ≥0∞) +
          (((withSearchHeights keys heights).entries.foldl
            (fun result entry => max result entry.height) 0 : ℕ) : ℝ≥0∞))
      by_cases member : heights ∈ dist.support
      · have valid := withSearchHeights_valid keys heights ordered (positive heights member)
        have hcost := navigation_records query (withSearchHeights keys heights) valid.2
        have htime : (searchNavigation query (withSearchHeights keys heights)).time ≤
            heightRecords (((withSearchHeights keys heights).entries.takeWhile
              (fun e => decide (e.key < query))).map Entry.height) +
            (withSearchHeights keys heights).entries.foldl
              (fun result entry => max result entry.height) 0 := by
          rw [hcost]
          exact Nat.add_le_add_left (Nat.sub_le _ _) _
        apply mul_le_mul le_rfl _ zero_le zero_le
        exact_mod_cast htime
      · have hz : dist heights = 0 := (PMF.apply_eq_zero_iff dist heights).mpr member
        rw [hz, zero_mul, zero_mul]
    _ = dist.expectENN (fun heights => (heightRecords
        (((withSearchHeights keys heights).entries.takeWhile (fun e => decide (e.key < query))).map
          Entry.height) : ℝ≥0∞)) +
        dist.expectENN (fun heights => (((withSearchHeights keys heights).entries.foldl
          (fun result entry => max result entry.height) 0 : ℕ) : ℝ≥0∞)) := by
      change dist.expectENN ((fun heights => (heightRecords
        (((withSearchHeights keys heights).entries.takeWhile (fun e => decide (e.key < query))).map
          Entry.height) : ℝ≥0∞)) + (fun heights => (((withSearchHeights keys heights).entries.foldl
            (fun result entry => max result entry.height) 0 : ℕ) : ℝ≥0∞))) = _
      rw [PMF.expectENN_add]
    _ ≤ (∑ r ∈ Finset.range keys.length, 2 / (r + 1 : ℝ≥0∞)) +
        (1 + ∑ r ∈ Finset.range keys.length, 2 / (r + 1 : ℝ≥0∞)) :=
      add_le_add (expected_search_records keys dist independent geometric query)
        (expected_maximum_height keys dist independent geometric)
    _ ≤ _ := reciprocal_sum_log_bound keys.length nonempty

/-- Expected skip-list search navigation is bounded by a universal constant times `log(n + 1)`
for any nonempty list of distinct ordered keys and any fixed query, including an absent key.
The keys, values and query are fixed before sampling jointly independent positive tower heights
with `Pr[h ≥ i] = 2⁻(i-1)` for `i ≥ 1`. Page level `i` is library level `i - 1`, where
visibility is `i - 1 < h`. For every height assignment in the support, the list built from
these heights is valid, its abstraction is the key-value list, and the costed search with its
final next-key equality test returns `lookup`'s value; that test increases the expected cost by at
most one. The bounds are stated for extended-real expectations.

Source: W. Pugh, *Skip Lists: A Probabilistic Alternative to Balanced Trees*, Communications
of the ACM 33(6):668–676, 1990, Figure 2, “Analysis of Expected Search Cost” and
“Number of Comparisons”, DOI: 10.1145/78973.78977. -/
public theorem expected_search_navigation_cost {α β : Type*} :
    ∃ C : ℝ, 0 < C ∧
      ∀ [LinearOrder α] (keys : List (α × β))
        (nonempty : 1 ≤ keys.length)
        (ordered : keys.Pairwise fun left right => left.1 < right.1)
        (dist : PMF (Fin keys.length → ℕ))
        (positive : ∀ heights ∈ dist.support, ∀ j, 0 < heights j)
        (independent : ProbabilityTheory.iIndepFun
          (fun j heights => heights j) dist.toMeasure)
        (geometric : ∀ (j : Fin keys.length) (i : ℕ), 1 ≤ i →
          dist.toMeasure {heights | i ≤ heights j} = ((2 : ℝ≥0∞)⁻¹) ^ (i - 1))
        (query : α),
        (∀ heights ∈ dist.support,
          (withSearchHeights keys heights).Valid ∧
          (withSearchHeights keys heights).abstraction = keys ∧
          (searchWithEquality query (withSearchHeights keys heights)).ret =
            lookup query (withSearchHeights keys heights)) ∧
        TimeM.expectedTime (fun heights => searchNavigation query
          (withSearchHeights keys heights)) dist ≤
            ENNReal.ofReal (C * Real.log ((keys.length : ℝ) + 1)) ∧
        TimeM.expectedTime (fun heights => searchWithEquality query
          (withSearchHeights keys heights)) dist ≤
            TimeM.expectedTime (fun heights => searchNavigation query
              (withSearchHeights keys heights)) dist + 1
    := by
  refine ⟨16, by norm_num, ?_⟩
  intro inst keys nonempty ordered dist positive independent geometric query
  refine ⟨?_, ?_, equality_expected_overhead keys dist query⟩
  · intro heights member
    have valid := withSearchHeights_valid keys heights ordered (positive heights member)
    exact ⟨valid, withSearchHeights_abstraction keys heights,
      searchWithEquality_correct query _ valid⟩
  · exact expected_navigation_log_bound keys nonempty ordered dist positive independent
      geometric query

end Cslib.Algorithms.Lean.SkipList
