/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Streaming.MisraGries
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Log

/-!
# Exact frequent items with a second Misra–Gries pass

The first pass retains only candidate keys; its approximate counters must *not* be used as
exact frequencies. The second pass initializes a counter at zero for each retained key, and
increments only those counters. This yields the exact strict-threshold set, without building a
frequency table indexed by the whole universe.

Source: A. Chakrabarti, *Data Stream Algorithms* (July 2025), Theorem 1.3.1 and §1.4.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MisraGries

variable {X : Type*} [DecidableEq X]

/-- Candidate keys retained after the first pass. -/
def candidates (k : ℕ) (s : List X) : Finset X := ((run k s).1.map Prod.fst).toFinset

/-- For `k ≥ 1`, every item occurring more than `s.length / k` times survives. The
cross-multiplied hypothesis below is also unambiguous at zero, where it is never satisfied. -/
theorem mem_candidates_of_heavy {k : ℕ} {s : List X} {x : X} (hh : s.length < s.count x * k) :
    x ∈ candidates k s := by
  classical
  by_contra hn
  have hx : x ∉ (run k s).1.map Prod.fst := by simpa [candidates] using hn
  have hz : counter (run k s).1 x = 0 := by
    unfold counter
    have emp : (run k s).1.filter (fun e => decide (e.1 = x)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      simpa only [decide_eq_true_eq] using fun h => hx (List.mem_map.mpr ⟨a, ha, h⟩)
    simp [emp]
  have h := error_bound k s x
  rw [hz, Nat.sub_zero] at h
  omega

/-- Folds over `s` and, at token `v`, adds 1 to the count of each record of `z` whose key is `v`. -/
def recount (s : List X) (z : List (X × ℕ)) : List (X × ℕ) :=
  s.foldl (fun table v => table.map fun e => (e.1, e.2 + if e.1 = v then 1 else 0)) z

/-- The counterpart of each original record has exactly its initial count plus the number
of occurrences of its key. The keys and their order are unchanged. -/
theorem recount_eq_count (s : List X) (z : List (X × ℕ)) :
    recount s z = z.map (fun e => (e.1, e.2 + s.count e.1)) := by
  induction s generalizing z with
  | nil => simp [recount]
  | cons a s ih =>
    rw [recount, List.foldl_cons]
    change recount s _ = _
    rw [ih, List.map_map]
    apply List.map_congr_left
    intro e _
    by_cases ha : e.1 = a
    · simp [Function.comp_apply, ha, Nat.add_comm, Nat.add_left_comm]
    · simp [Function.comp_apply, ha, List.count_cons_of_ne (Ne.symm ha)]

/-- Folds over `s` with the step $(\ell, z) \mapsto (\ell + 1, \dots)$ at token `v`, where $\dots$
is `z` with 1 added to the count of each record whose key is `v`: the stream length and the
candidate frequencies are counted in one traversal. -/
def recountWithLength (s : List X) (z : ℕ × List (X × ℕ)) : ℕ × List (X × ℕ) :=
  s.foldl (fun st v => (st.1 + 1, st.2.map fun e =>
    (e.1, e.2 + if e.1 = v then 1 else 0))) z

/-- Fusing the length count with the update of the table does not change any counter. -/
theorem recountWithLength_eq (s : List X) (z : ℕ × List (X × ℕ)) :
    recountWithLength s z = (z.1 + s.length, recount s z.2) := by
  induction s generalizing z with
  | nil => simp [recountWithLength, recount]
  | cons a s ih =>
    rw [recountWithLength, List.foldl_cons]
    change recountWithLength s _ = _
    rw [ih]
    simp [recount, Nat.add_comm, Nat.add_left_comm]

/-- The keys `x` of $\mathrm{candidates}\ k\ s$ with $m < f_x \cdot k$, with $m$ and $f_x$ counted
in the second pass: $m$ is the stream length and $f_x$ the count of `x`, from counters initialized
at zero. Equality with the threshold is not enough. -/
def frequentItems (k : ℕ) (s : List X) : Finset X :=
  let st := recountWithLength s (0, (run k s).1.map fun e => (e.1, 0))
  ((st.2.filter fun e => st.1 < e.2 * k).map Prod.fst).toFinset

/-- The output is precisely the strict heavy hitters, without a counter for any discarded key. -/
theorem mem_frequentItems_iff (k : ℕ) (s : List X) (x : X) :
    x ∈ frequentItems k s ↔ s.length < s.count x * k := by
  classical
  have hmem : x ∈ frequentItems k s ↔ x ∈ candidates k s ∧ s.length < s.count x * k := by
    simp only [frequentItems, recountWithLength_eq, recount_eq_count, List.map_map, candidates,
      List.mem_toFinset,
      List.mem_map, List.mem_filter, decide_eq_true_eq, Function.comp_apply, Nat.zero_add]
    constructor
    · rintro ⟨a, ⟨⟨b, hb, rfl⟩, hh⟩, rfl⟩
      exact ⟨⟨b, hb, rfl⟩, hh⟩
    · rintro ⟨⟨b, hb, rfl⟩, hh⟩
      exact ⟨_, ⟨⟨b, hb, rfl⟩, hh⟩, rfl⟩
  exact hmem.trans ⟨And.right, fun hh => ⟨mem_candidates_of_heavy hh, hh⟩⟩

/-- The first pass retains no more than `k - 1` distinct keys, hence this is also the
number of counters required for the recount (not the cardinality of the alphabet). -/
theorem card_candidates_le (k : ℕ) (s : List X) : (candidates k s).card ≤ k - 1 := by
  simpa [candidates, List.toFinset_card_of_nodup (run_nodup k s)] using run_length_le k s

/-- A padded table with one optional key and one bounded counter in each slot admits a
fixed-width binary representation. Each key field also represents the unused-slot marker.
The counter can represent zero through the total number of input tokens, inclusive. -/
theorem paddedTable_fits (n m k : ℕ) :
    Fintype.card (Fin (k - 1) → Option (Fin n) × Fin (m + 1)) ≤
      2 ^ ((k - 1) * (Nat.clog 2 (n + 1) + Nat.clog 2 (m + 1))) := by
  simp only [Fintype.card_pi_const, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  have hc := Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) (n + 1))
    (Nat.le_pow_clog (by decide : 1 < 2) (m + 1))
  calc ((n + 1) * (m + 1)) ^ (k - 1) ≤ _ := Nat.pow_le_pow_left hc (k - 1)
       _ = _ := by rw [← pow_add, ← pow_mul, Nat.mul_comm]

/-- There is some padded table, with $k - 1$ slots each holding an optional key and a counter in
$\mathrm{Fin}\,(\mathrm{seen.length} + 1)$, whose keys are exactly the candidates
$\mathrm{candidates}\ k\ s$ and whose counter on key `x` is $\mathrm{seen.count}\ x$, for any list
`seen`. -/
theorem exists_paddedRecount {n k : ℕ} (s seen : List (Fin n)) :
    ∃ table : Fin (k - 1) → Option (Fin n) × Fin (seen.length + 1),
      ∀ x, (x ∈ candidates k s ↔ ∃ i, (table i).1 = some x) ∧
        ∀ i, (table i).1 = some x → ((table i).2 : ℕ) = seen.count x := by
  classical
  let keys := ((run k s).1.map Prod.fst)
  have bound : keys.length ≤ k - 1 := by simpa [keys] using run_length_le k s
  let tab (i : Fin (k - 1)) : Option (Fin n) × Fin (seen.length + 1) :=
    if h : i.val < keys.length then
      (some keys[i.val], ⟨seen.count keys[i.val], Nat.lt_succ_of_le List.count_le_length⟩)
    else (none, 0)
  refine ⟨tab, fun x => ⟨⟨fun hx => ?_, fun hex => ?_⟩, fun i hi => ?_⟩⟩
  · have hx' : x ∈ keys := by simpa [keys, candidates] using hx
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hx'
    exact ⟨⟨j, hj.trans_le bound⟩, by simp [tab, hj, he]⟩
  · obtain ⟨i, hi⟩ := hex
    by_cases h : i.val < keys.length
    · have hkey : keys[i.val] = x := by simpa [tab, h] using hi
      simpa [candidates, keys, ← hkey] using List.getElem_mem (l := keys) (n := i.val) h
    · simp [tab, h] at hi
  · by_cases h : i.val < keys.length
    · have hkey : keys[i.val] = x := by simpa [tab, h] using hi
      simp [tab, h, hkey]
    · simp [tab, h] at hi

end Cslib.Algorithms.Lean.MisraGries
