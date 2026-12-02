/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Batteries/Data/List/Basic.lean` (Batteries, `List.toChunks`):
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Leonardo de Moura
-/

module

public import CSLibExt.Algorithms.Lean.Selection.MedianOfMedians
import Mathlib.Tactic.Linarith

/-!
# Structural events of median-of-medians selection

`medianOfMedians` charges one tick per order comparison; list construction, length
computations, rank checks and recursion are free there. This module runs the same selector with
a structural-event counter. Each metered component follows its counterpart step by step and
returns the same value (`medianOfMediansEvents_ret` and the other `_ret` theorems). Each
tick counts the specified unit events at its step:

* order comparisons, including every comparison charged by `medianOfMedians`;
* structural steps of list traversal and construction, partition records, optional results,
  and the chunking scan's array operations and copies;
* rank, length and lookup checks, natural-number arithmetic used by selection, and entry into
  each quickselect or median-of-medians loop step.

Helper recursion is not a separately charged operation: for example, a nonempty partition
cell incurs a visit, a comparison, a cons and a record, and then continues on the tail without
a fifth charge. Combined steps have the charge stated at their tick; they need not be counted
as separate machine operations. Lengths are charged at each use as written, even where a
compiler could share them. The bookkeeping of the counter itself is not charged. This is an
event count, not a RAM, bit-complexity, allocation or machine-time bound.

The chunking scan adapts `List.toChunks` from Batteries, version pinned by the Lake manifest
(see the source notice above). Its result is specified by the public facts on the canonical
chunks.

The selector makes at most $41c + 2n + 2530$ events on a list of length $n$, where $c$ is the
comparison count of `medianOfMedians`, so at most $3282n + 2530$ events by the published bound
$c \le 80n$, and at most $5812n$ events when $n \ge 1$. A call on more than $140$ entries makes
at least $n - \lceil n/5 \rceil$ comparisons while sorting its groups, which pays for its linear
structural work and for the constant work of its at most two recursive calls; a call on at most
$140$ entries runs quickselect, whose structural work is at most seven events per comparison
plus $15$ per step. Conversely every comparison is an event (`medianOfMedians_time_le_events`).
-/

@[expose] public section

set_option autoImplicit false
universe u

namespace Cslib.Algorithms.Lean.TimeM

variable {α : Type u} [LinearOrder α]

/-! ### Three-way partition -/

/- **Three-way partition with structural events.** Let $p$ be an element of a linearly ordered
type $\alpha$. This computation partitions a list over $\alpha$ around $p$ as the stable
three-way partition does, charging structural events. On the empty list it charges $2$ events,
for reaching the empty list and building the empty record. On a list with head $x$ it charges
$4$ events, for visiting the cell, comparing $x$ with $p$ and building one list cell and one
record, and it partitions the tail. -/
def partition3Events (pivot : α) : List α → TimeM Nat (ThreeWayPartition α)
  | [] => do
      -- reach `[]` and build the empty record
      TimeM.tick 2
      pure { below := [], equal := [], above := [] }
  | x :: xs => do
      -- visit the cell, compare it with the pivot, build one cell and one record
      TimeM.tick 4
      let parts ← partition3Events pivot xs
      match cmp x pivot with
      | .lt => return { parts with below := x :: parts.below }
      | .eq => return { parts with equal := x :: parts.equal }
      | .gt => return { parts with above := x :: parts.above }

/- **The metered partition returns the stable three-way partition.** For every element $p$ of a
linearly ordered type and every list $L$, the three-way partition of $L$ around $p$ with
structural events returns the same below, equal and above lists as the stable three-way
partition of $L$ around $p$. -/
theorem partition3Events_ret (pivot : α) (xs : List α) :
    (partition3Events pivot xs).ret = (partition3 pivot xs).ret := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases hcmp : cmp x pivot <;> simp [partition3Events, partition3, hcmp, ih]

/- **Structural events of the three-way partition.** For every element $p$ of a linearly
ordered type and every list $L$ of length $n$, the three-way partition of $L$ around $p$ with
structural events charges exactly $4n + 2$ events. -/
theorem partition3Events_time (pivot : α) (xs : List α) :
    (partition3Events pivot xs).time = 4 * xs.length + 2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases hcmp : cmp x pivot <;> simp [partition3Events, hcmp, ih] <;> omega

/-! ### Insertion sort -/

/- **Insertion with structural events.** Let $a$ be an element of a linearly ordered type.
Inserting $a$ into the empty list charges $2$ events, for reaching the empty list and building
$[a]$. Inserting $a$ into a list with head $b$ and tail $l$ charges $2$ events, for visiting the
cell and comparing $a \le b$. If $a \le b$ it charges $2$ more events and returns $a$ followed
by $b$ and $l$; otherwise it inserts $a$ into $l$ and charges $1$ more event for putting $b$ in
front of the result. -/
def insertionSortInsertEvents (a : α) : List α → TimeM Nat (List α)
  | [] => do
      -- reach `[]` and build `[a]`
      TimeM.tick 2
      pure [a]
  | b :: xs => do
      -- visit the cell and compare `a ≤ b`
      TimeM.tick 2
      if a ≤ b then do
        -- build `a :: b :: xs`
        TimeM.tick 2
        pure (a :: b :: xs)
      else do
        let tail ← insertionSortInsertEvents a xs
        -- build `b :: tail`
        TimeM.tick 1
        pure (b :: tail)

/- **Metered insertion returns the costed insertion.** For every element $a$ and every list $l$
over a linearly ordered type, insertion of $a$ into $l$ with structural events returns the same
list as costed insertion of $a$ into $l$. -/
theorem insertionSortInsertEvents_ret (a : α) (xs : List α) :
    (insertionSortInsertEvents a xs).ret = (insertionSortInsert a xs).ret := by
  rw [ret_insertionSortInsert]
  induction xs with
  | nil => simp [insertionSortInsertEvents]
  | cons b xs ih =>
      by_cases h : a ≤ b <;> simp [insertionSortInsertEvents, List.orderedInsert_cons, h, ih]

/- **Structural events of one insertion.** For every element $a$ and every list $l$ of length
$n$ over a linearly ordered type, insertion of $a$ into $l$ with structural events charges at
most $3n + 4$ events. -/
theorem insertionSortInsertEvents_time (a : α) (xs : List α) :
    (insertionSortInsertEvents a xs).time ≤ 3 * xs.length + 4 := by
  induction xs with
  | nil => simp [insertionSortInsertEvents]
  | cons b xs ih =>
      by_cases h : a ≤ b
      · simp [insertionSortInsertEvents, h]
      · simp [insertionSortInsertEvents, h]
        omega

/- **Insertion sort with structural events.** On the empty list, insertion sort with structural
events charges $1$ event for reaching it and returns the empty list. On a list with head $a$ and
tail $l$, it charges $1$ event for visiting the cell, sorts $l$, and inserts $a$ into the result
by insertion with structural events. -/
def insertionSortEvents : List α → TimeM Nat (List α)
  | [] => do
      -- reach `[]`
      TimeM.tick 1
      pure []
  | a :: xs => do
      -- visit the cell
      TimeM.tick 1
      let sorted ← insertionSortEvents xs
      insertionSortInsertEvents a sorted

/- **Metered insertion sort returns insertion sort.** For every list $l$ over a linearly ordered
type, insertion sort with structural events returns the same list as insertion sort with
comparison costs. -/
theorem insertionSortEvents_ret (xs : List α) :
    (insertionSortEvents xs).ret = (insertionSort xs).ret := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp [insertionSortEvents, insertionSort, TimeM.bind, ih, insertionSortInsertEvents_ret]

/- **Structural events of insertion sort.** For every list of length $n$ over a linearly
ordered type, insertion sort with structural events charges at most $(3n + 5)n + 1$ events. -/
theorem insertionSortEvents_time (xs : List α) :
    (insertionSortEvents xs).time ≤ (3 * xs.length + 5) * xs.length + 1 := by
  induction xs with
  | nil => simp [insertionSortEvents]
  | cons a xs ih =>
      have hinsert := insertionSortInsertEvents_time a (insertionSortEvents xs).ret
      have hlength : (insertionSortEvents xs).ret.length = xs.length := by
        rw [insertionSortEvents_ret]
        exact (insertionSort_perm xs).length_eq
      simp only [insertionSortEvents, time_bind, time_tick, hlength] at hinsert ⊢
      simp only [List.length_cons]
      nlinarith

/-! ### Chunks and lookups -/

/- **Chunking loop with structural events.** This is the loop of the canonical Batteries
grouping of a list into chunks of size $n$, charging structural events. Its arguments are the
remaining list, the current chunk $A$, an array, and the finished chunks $G$, an array of lists.
On the empty list it charges $|A| + |G| + 5$ events, for reaching the empty list, copying $A$
into a list, appending that list to $G$ and copying $G$ into the list it returns. On a list with
head $x$ it charges $3$ events, for visiting the cell, reading the size of $A$ and comparing it
with $n$. If $|A| = n$ it charges $|A| + 4$ more events, for copying $A$ into a list, appending
it to $G$, allocating a new chunk and adding $x$ to it; otherwise it charges $1$ more event for
adding $x$ to $A$. It then continues with the tail. -/
def toChunksGoEvents {β : Type u} (n : Nat) :
    List β → Array β → Array (List β) → TimeM Nat (List (List β))
  | [], acc₁, acc₂ => do
      -- reach `[]`, copy `acc₁` into a list, push it, copy the chunks into a list
      TimeM.tick (acc₁.size + acc₂.size + 5)
      pure (acc₂.push acc₁.toList |>.toList)
  | x :: xs, acc₁, acc₂ => do
      -- visit the cell, read the size of `acc₁` and compare it with `n`
      TimeM.tick 3
      if acc₁.size == n then do
        -- copy `acc₁` into a list, push it, allocate a new chunk and push `x`
        TimeM.tick (acc₁.size + 4)
        toChunksGoEvents n xs ((Array.mkEmpty n).push x) (acc₂.push acc₁.toList)
      else do
        -- push `x`
        TimeM.tick 1
        toChunksGoEvents n xs (acc₁.push x) acc₂

private theorem chunk_head_tail {β : Type u} {n : Nat} {c : List β} {L : List (List β)}
    (hc : c.length ≤ n) (hfull : ∀ d ∈ (c :: L).dropLast, d.length = n) :
    (c ++ L.flatten).take n = c ∧ (c ++ L.flatten).drop n = L.flatten ∧
      ∀ d ∈ L.dropLast, d.length = n := by
  cases L with
  | nil => simp [List.take_of_length_le hc, List.drop_of_length_le hc]
  | cons e L =>
      have hcn : c.length = n := hfull c (by simp)
      exact ⟨List.take_left' hcn, List.drop_left' hcn, fun d hd => hfull d (by simp [hd])⟩

/- Nonempty chunks of length at most $n$, all of length $n$ except the last, are determined by
their concatenation. -/
private theorem chunks_eq_of_flatten_eq {β : Type u} {n : Nat} :
    ∀ {L M : List (List β)}, L.flatten = M.flatten →
      (∀ c ∈ L, c ≠ [] ∧ c.length ≤ n) → (∀ c ∈ L.dropLast, c.length = n) →
      (∀ c ∈ M, c ≠ [] ∧ c.length ≤ n) → (∀ c ∈ M.dropLast, c.length = n) → L = M
  | [], [], _, _, _, _, _ => rfl
  | [], c :: _, h, _, _, hM, _ =>
      absurd (List.flatten_eq_nil_iff.mp h.symm c (by simp)) (hM c (by simp)).1
  | c :: _, [], h, hL, _, _, _ =>
      absurd (List.flatten_eq_nil_iff.mp h c (by simp)) (hL c (by simp)).1
  | c :: L, d :: M, h, hL, fL, hM, fM => by
      obtain ⟨hc, hcL, fL'⟩ := chunk_head_tail (hL c (by simp)).2 fL
      obtain ⟨hd, hdM, fM'⟩ := chunk_head_tail (hM d (by simp)).2 fM
      rw [List.flatten_cons, List.flatten_cons] at h
      rw [h] at hc hcL
      exact List.cons_eq_cons.mpr ⟨hc.symm.trans hd, chunks_eq_of_flatten_eq (hcL.symm.trans hdM)
        (fun e he => hL e (List.mem_cons_of_mem c he)) fL'
        (fun e he => hM e (List.mem_cons_of_mem d he)) fM'⟩

private theorem toChunks_nil {β : Type u} (n : Nat) : ([] : List β).toChunks n = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun c hc => List.ne_nil_of_mem_toChunks n [] c hc
    (List.flatten_eq_nil_iff.mp (List.flatten_toChunks n []) c hc)

/- For $n > 0$, the chunks of size $n$ of a nonempty list are its first $n$ entries followed by
the chunks of the remaining entries. -/
private theorem toChunks_eq_take_cons {β : Type u} {n : Nat} (hn : 0 < n) {xs : List β}
    (hxs : xs ≠ []) : xs.toChunks n = xs.take n :: (xs.drop n).toChunks n := by
  refine chunks_eq_of_flatten_eq (by simp) (fun c hc => ⟨List.ne_nil_of_mem_toChunks n xs c hc,
    List.length_le_of_mem_toChunks n xs hn c hc⟩) (List.length_eq_of_mem_dropLast_toChunks n xs)
    (fun c hc => ?_) (fun c hc => ?_)
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨by simp [hxs]; omega, List.length_take_le _ _⟩
    · exact ⟨List.ne_nil_of_mem_toChunks n _ c hc, List.length_le_of_mem_toChunks n _ hn c hc⟩
  · by_cases hd : xs.drop n = []
    · simp [hd, toChunks_nil] at hc
    · have hne : (xs.drop n).toChunks n ≠ [] := fun h =>
        hd (by simpa [h] using (List.flatten_toChunks n (xs.drop n)).symm)
      rw [List.dropLast_cons_of_ne_nil hne] at hc
      rcases List.mem_cons.mp hc with rfl | hc
      · simp only [List.drop_eq_nil_iff, Nat.not_le] at hd
        simp only [List.length_take]
        omega
      · exact List.length_eq_of_mem_dropLast_toChunks n _ c hc

private theorem toChunksGoEvents_ret {β : Type u} (n : Nat) (xs : List β) (acc₁ : Array β)
    (acc₂ : Array (List β)) (hpos : 0 < acc₁.size) (hle : acc₁.size ≤ n) :
    (toChunksGoEvents n xs acc₁ acc₂).ret = acc₂.toList ++ (acc₁.toList ++ xs).toChunks n := by
  have hn : 0 < n := Nat.lt_of_lt_of_le hpos hle
  induction xs generalizing acc₁ acc₂ with
  | nil =>
      have hne : acc₁.toList ≠ [] := List.ne_nil_of_length_pos (by simpa using hpos)
      have hlen : acc₁.toList.length ≤ n := by simpa using hle
      rw [List.append_nil, toChunks_eq_take_cons hn hne, List.take_of_length_le hlen,
        List.drop_of_length_le hlen, toChunks_nil]
      simp [toChunksGoEvents]
  | cons x xs ih =>
      by_cases h : acc₁.size = n
      · have hlen : acc₁.toList.length = n := by simpa using h
        rw [toChunks_eq_take_cons hn (by simp), List.take_left' hlen, List.drop_left' hlen]
        simp [toChunksGoEvents, h, ih #[x] (acc₂.push acc₁.toList) (by simp) (by simp; omega)]
      · simp [toChunksGoEvents, h, ih (acc₁.push x) acc₂ (by simp) (by simp; omega)]

/- **Structural events of the chunking loop.** Let $n \ge 4$. For every list $L$, current chunk
$A$ and finished chunks $G$, the chunking loop with chunk size $n$ and structural events charges
at most $6|L| + 2|A| + |G| + 5$ events. -/
theorem toChunksGoEvents_time {β : Type u} (n : Nat) (hn : 4 ≤ n) (xs : List β)
    (acc₁ : Array β) (acc₂ : Array (List β)) :
    (toChunksGoEvents n xs acc₁ acc₂).time ≤
      6 * xs.length + 2 * acc₁.size + acc₂.size + 5 := by
  induction xs generalizing acc₁ acc₂ with
  | nil => simp [toChunksGoEvents]; omega
  | cons x xs ih =>
      by_cases h : acc₁.size = n
      · have hrec := ih ((Array.mkEmpty n).push x) (acc₂.push acc₁.toList)
        simp only [Array.size_push] at hrec
        simp [toChunksGoEvents, h] at hrec ⊢
        omega
      · have hrec := ih (acc₁.push x) acc₂
        simp only [Array.size_push] at hrec
        simp [toChunksGoEvents, h]
        omega

/- **Chunking with structural events.** This is the canonical Batteries grouping of a list into
consecutive chunks of size $n$, the last possibly shorter, charging structural events. The empty
list costs $1$ event and gives no chunk. For $n = 0$ a nonempty list costs $2$ events and gives
the single chunk consisting of the whole list. Otherwise a list with head $x$ and tail $T$ costs
$4$ events, for visiting the cell, allocating the current and the finished chunks and adding $x$
to the current chunk, followed by the chunking loop with structural events on $T$. -/
def toChunksEvents {β : Type u} : Nat → List β → TimeM Nat (List (List β))
  | _, [] => do
      -- reach `[]`
      TimeM.tick 1
      pure []
  | 0, xs => do
      -- visit the first cell and build `[xs]`
      TimeM.tick 2
      pure [xs]
  | n, x :: xs => do
      -- visit the cell, allocate the two arrays and push `x`
      TimeM.tick 4
      toChunksGoEvents n xs #[x] #[]

/- **Metered chunking returns the canonical chunks.** For every natural number $n$ and every
list $L$, chunking $L$ into chunks of size $n$ with structural events returns the canonical
Batteries chunks of $L$ of size $n$. -/
theorem toChunksEvents_ret {β : Type u} (n : Nat) (xs : List β) :
    (toChunksEvents n xs).ret = xs.toChunks n := by
  cases xs with
  | nil => simp [toChunksEvents, toChunks_nil]
  | cons x xs =>
      cases n with
      | zero =>
          have hflat := List.flatten_toChunks 0 (x :: xs)
          have hne := List.ne_nil_of_mem_toChunks 0 (x :: xs)
          have hfull := List.length_eq_of_mem_dropLast_toChunks 0 (x :: xs)
          generalize (x :: xs).toChunks 0 = L at hflat hne hfull ⊢
          match L, hflat, hne, hfull with
          | [], hflat, _, _ => simp at hflat
          | [c], hflat, _, _ => simpa [toChunksEvents] using hflat.symm
          | c :: _ :: _, _, hne, hfull =>
              exact absurd (List.eq_nil_of_length_eq_zero (hfull c (by simp))) (hne c (by simp))
      | succ n =>
          simp [toChunksEvents, toChunksGoEvents_ret (n + 1) xs #[x] #[] (by simp) (by simp)]

/- **Structural events of chunking.** Let $n \ge 4$. For every list $L$, chunking $L$ into
chunks of size $n$ with structural events charges at most $6|L| + 5$ events. -/
theorem toChunksEvents_time {β : Type u} (n : Nat) (hn : 4 ≤ n) (xs : List β) :
    (toChunksEvents n xs).time ≤ 6 * xs.length + 5 := by
  cases xs with
  | nil => simp [toChunksEvents]
  | cons x xs =>
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have h := toChunksGoEvents_time (k + 1) hn xs #[x] #[]
      simp [toChunksEvents] at h ⊢
      omega

/- **Index lookup with structural events.** Looking up the zero-based position $i$ of a list
returns the entry at position $i$, or nothing if the list is too short. It charges $1$ event for
reaching the empty list, $2$ events for the cell at position $i$, for visiting it and building
the result, and $2$ events for each earlier cell, for visiting it and decrementing the
position. -/
def getElem?Events {β : Type u} : List β → Nat → TimeM Nat (Option β)
  | [], _ => do
      -- reach `[]`
      TimeM.tick 1
      pure none
  | x :: _, 0 => do
      -- visit the cell and build `some x`
      TimeM.tick 2
      pure (some x)
  | _ :: xs, i + 1 => do
      -- visit the cell and decrement the position
      TimeM.tick 2
      getElem?Events xs i

/- **Metered lookup returns the list lookup.** For every list $L$ and every natural number $i$,
index lookup with structural events returns the entry of $L$ at zero-based position $i$ if there
is one, and nothing otherwise. -/
theorem getElem?Events_ret {β : Type u} (xs : List β) (i : Nat) :
    (getElem?Events xs i).ret = xs[i]? := by
  induction xs generalizing i with
  | nil => simp [getElem?Events]
  | cons x xs ih => cases i <;> simp [getElem?Events, ih]

/- **Structural events of a lookup.** For every list $L$ of length $n$ and every natural number
$i$, index lookup at position $i$ with structural events charges at most $2n + 1$ events. -/
theorem getElem?Events_time {β : Type u} (xs : List β) (i : Nat) :
    (getElem?Events xs i).time ≤ 2 * xs.length + 1 := by
  induction xs generalizing i with
  | nil => simp [getElem?Events]
  | cons x xs ih =>
      cases i with
      | zero =>
          simp [getElem?Events]
          omega
      | succ i =>
          have h := ih i
          simp [getElem?Events]
          omega

/-! ### Group medians -/

/- **Group medians with structural events.** Given a list $L$ over a linear order, this
computation cuts $L$ into consecutive groups of five entries, the last possibly shorter, by
chunking with structural events, and then processes the groups in order. Reaching the end of
the groups costs $1$ event. For a group $g$ it charges $|g| + 4$ events, for visiting the group
and computing $\lfloor (|g| - 1)/2 \rfloor$; it sorts $g$ by insertion sort with structural
events, processes the remaining groups, looks up position $\lfloor (|g| - 1)/2 \rfloor$ of the
sorted group with structural events and charges $1$ event for inspecting the result. If an
entry $x$ was found, it charges $1$ more event for putting $x$ in front of the medians of the
remaining groups. -/
def medianOfMediansGroupsEvents (xs : List α) : TimeM Nat (List α) :=
  let rec loop : List (List α) → TimeM Nat (List α)
    | [] => do
        -- reach `[]`
        TimeM.tick 1
        pure []
    | group :: groups => do
        -- visit the cell, compute the length of the group, subtract one and halve
        TimeM.tick (group.length + 4)
        let sorted ← insertionSortEvents group
        let tail ← loop groups
        let median ← getElem?Events sorted ((group.length - 1) / 2)
        -- inspect the lookup result
        TimeM.tick 1
        match median with
        | none => pure tail
        | some x => do
            -- build `x :: tail`
            TimeM.tick 1
            pure (x :: tail)
  do
    let groups ← toChunksEvents 5 xs
    loop groups

private theorem medianOfMediansGroupsEvents_loop_ret (groups : List (List α)) :
    (medianOfMediansGroupsEvents.loop groups).ret =
      (medianOfMediansGroups.loop groups).ret := by
  induction groups with
  | nil => rfl
  | cons group groups ih =>
      cases h : (List.insertionSort (fun x y => x ≤ y) group)[(group.length - 1) / 2]? <;>
        simp [medianOfMediansGroupsEvents.loop, medianOfMediansGroups.loop,
          insertionSortEvents_ret, getElem?Events_ret, ih, h]

/- **Metered group medians return the group medians.** For every list $L$ over a linear order,
the group medians of $L$ computed with structural events are the group medians of $L$. -/
theorem medianOfMediansGroupsEvents_ret (xs : List α) :
    (medianOfMediansGroupsEvents xs).ret = (medianOfMediansGroups xs).ret := by
  simp only [medianOfMediansGroupsEvents, ret_bind, toChunksEvents_ret,
    medianOfMediansGroupsEvents_loop_ret]
  rfl

private theorem medianOfMediansGroupsEvents_loop_time (groups : List (List α))
    (hgroups : ∀ group ∈ groups, group.length ≤ 5) :
    (medianOfMediansGroupsEvents.loop groups).time ≤
      23 * (groups.map List.length).sum + 8 * groups.length + 1 := by
  induction groups with
  | nil => simp [medianOfMediansGroupsEvents.loop]
  | cons group groups ih =>
      have hsize := hgroups group (by simp)
      have htail := ih (fun other hother => hgroups other (by simp [hother]))
      have hsort := insertionSortEvents_time group
      have hsortLength : (insertionSortEvents group).ret.length = group.length := by
        rw [insertionSortEvents_ret]
        exact (insertionSort_perm group).length_eq
      have hindex := getElem?Events_time (insertionSortEvents group).ret
        ((group.length - 1) / 2)
      have hquad : (3 * group.length + 5) * group.length ≤ 20 * group.length :=
        Nat.mul_le_mul_right _ (by omega)
      rw [hsortLength] at hindex
      simp only [medianOfMediansGroupsEvents.loop, time_bind, time_tick, List.map_cons,
        List.sum_cons, List.length_cons]
      split <;> simp only [time_pure, time_bind, time_tick] <;> omega

/- **Structural events of the group medians.** For every list of length $n$ over a linear
order, computing its group medians with structural events charges at most
$29n + 8\lfloor (n + 4)/5 \rfloor + 6$ events. -/
theorem medianOfMediansGroupsEvents_time (xs : List α) :
    (medianOfMediansGroupsEvents xs).time ≤
      29 * xs.length + 8 * ((xs.length + 4) / 5) + 6 := by
  have hchunks := toChunksEvents_time 5 (by decide) xs
  have hgroups : ∀ group ∈ xs.toChunks 5, group.length ≤ 5 :=
    fun group hgroup => List.length_le_of_mem_toChunks 5 xs (by decide) group hgroup
  have hloop := medianOfMediansGroupsEvents_loop_time (xs.toChunks 5) hgroups
  have hcount := List.length_toChunks 5 xs (by decide)
  have hsum : ((xs.toChunks 5).map List.length).sum = xs.length := by
    rw [← List.length_flatten, List.flatten_toChunks]
  simp only [medianOfMediansGroupsEvents, time_bind, toChunksEvents_ret]
  omega

private theorem insertionSortInsert_time_pos (a b : α) (xs : List α) :
    1 ≤ (insertionSortInsert a (b :: xs)).time := by
  by_cases h : a ≤ b <;> simp [insertionSortInsert, h, compareLE, TimeM.bind]

private theorem insertionSort_length_le_time (xs : List α) :
    xs.length ≤ (insertionSort xs).time + 1 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      cases hsorted : (insertionSort xs).ret with
      | nil =>
          have hlength := (insertionSort_perm xs).length_eq
          rw [hsorted] at hlength
          simp only [List.length_nil] at hlength
          simp only [List.length_cons, ← hlength]
          omega
      | cons b sorted =>
          have hpos := insertionSortInsert_time_pos a b sorted
          simp only [insertionSort, TimeM.bind, hsorted, List.length_cons]
          omega

private theorem medianOfMediansGroups_loop_length_le_time (groups : List (List α)) :
    (groups.map List.length).sum ≤
      (medianOfMediansGroups.loop groups).time + groups.length := by
  induction groups with
  | nil => simp
  | cons group groups ih =>
      have hsort := insertionSort_length_le_time group
      simp only [medianOfMediansGroups.loop, time_bind, List.map_cons, List.sum_cons,
        List.length_cons]
      split <;> simp only [time_pure] <;> omega

private theorem medianOfMediansGroups_length_le_time (xs : List α) :
    xs.length ≤ (medianOfMediansGroups xs).time + (xs.length + 4) / 5 := by
  have h := medianOfMediansGroups_loop_length_le_time (xs.toChunks 5)
  have hcount := List.length_toChunks 5 xs (by decide)
  have hsum : ((xs.toChunks 5).map List.length).sum = xs.length := by
    rw [← List.length_flatten, List.flatten_toChunks]
  change xs.length ≤ (medianOfMediansGroups.loop (xs.toChunks 5)).time + _
  omega

/-! ### Quickselect -/

/- **Quickselect with structural events.** Given a list $L$ over a linear order and a zero-based
rank $k$, this computation charges $|L| + 2$ events for computing $|L|$ and testing $k < |L|$.
If $k \ge |L|$ it returns nothing. Otherwise it charges $|L| + 1$ events for computing $|L|$
again as the fuel and runs the following recursion on $(L, k)$. A call without fuel or on the
empty list costs $1$ event and returns nothing. A call on a list with first entry $p$ and
remaining entries $T$, with rank $r$, charges $1$ event for the call, forms the three-way
partition of $T$ around $p$ with structural events, with blocks $B$, $E$ and $A$, and charges
$|B| + 2$ events for computing $|B|$ and testing $r < |B|$. If $r < |B|$ it recurses on $B$
with rank $r$. Otherwise it charges $|B| + |E| + 5$ events for computing $|B| + |E| + 1$ and
testing $r$ against it; if $r < |B| + |E| + 1$ it charges $1$ more event and returns $p$, and
otherwise it charges $|B| + |E| + 5$ more events for computing $r - (|B| + |E| + 1)$ and
recurses on $A$ with that rank. -/
def quickselectEvents (xs : List α) (k : Nat) : TimeM Nat (Option α) :=
  let rec loop : Nat → List α → Nat → TimeM Nat (Option α)
    | 0, _, _ => do
        -- enter the call
        TimeM.tick 1
        pure none
    | _ + 1, [], _ => do
        -- enter the call and reach `[]`
        TimeM.tick 1
        pure none
    | fuel + 1, pivot :: tail, rank => do
        -- enter the call and visit the first cell
        TimeM.tick 1
        let parts ← partition3Events pivot tail
        -- compute the length of the lower block and compare the rank with it
        TimeM.tick (parts.below.length + 2)
        if rank < parts.below.length then
          loop fuel parts.below rank
        else do
          -- compute the lengths of the lower and equal blocks, add them and one, compare
          TimeM.tick (parts.below.length + parts.equal.length + 5)
          if rank < parts.below.length + parts.equal.length + 1 then do
            -- build `some pivot`
            TimeM.tick 1
            return some pivot
          else do
            -- recompute that sum and subtract it from the rank
            TimeM.tick (parts.below.length + parts.equal.length + 5)
            loop fuel parts.above (rank - (parts.below.length + parts.equal.length + 1))
  do
    -- compute the length of the input and compare the rank with it
    TimeM.tick (xs.length + 2)
    if k < xs.length then do
      -- compute the length again for the fuel
      TimeM.tick (xs.length + 1)
      loop xs.length xs k
    else pure none

private theorem quickselectEvents_loop_ret (fuel : Nat) (xs : List α) (k : Nat) :
    (quickselectEvents.loop fuel xs k).ret = (quickselect.loop fuel xs k).ret := by
  induction fuel generalizing xs k with
  | zero => rfl
  | succ fuel ih =>
      cases xs with
      | nil => rfl
      | cons pivot tail =>
          simp only [quickselectEvents.loop, quickselect.loop, ret_bind, partition3Events_ret]
          by_cases hbelow : k < (partition3 pivot tail).ret.below.length
          · simp only [ite_eq_left hbelow, ih]
          · by_cases hequal : k < (partition3 pivot tail).ret.below.length +
                (partition3 pivot tail).ret.equal.length + 1
            · simp [ite_eq_right hbelow, ite_eq_left hequal]
            · simp [ite_eq_right hbelow, ite_eq_right hequal, ih]

/- **Metered quickselect returns quickselect.** For every list $L$ over a linear order and every
natural number $k$, quickselect with structural events on $L$ at rank $k$ returns the same
result as quickselect on $L$ at rank $k$. -/
theorem quickselectEvents_ret (xs : List α) (k : Nat) :
    (quickselectEvents xs k).ret = (quickselect xs k).ret := by
  by_cases hk : k < xs.length
  · simp [quickselectEvents, quickselect, hk, quickselectEvents_loop_ret]
  · simp [quickselectEvents, quickselect, hk]

private theorem quickselectEvents_loop_time (fuel : Nat) (xs : List α) (k : Nat) :
    (quickselectEvents.loop fuel xs k).time ≤
      7 * (quickselect.loop fuel xs k).time + 15 * fuel + 1 := by
  induction fuel generalizing xs k with
  | zero => simp [quickselectEvents.loop, quickselect.loop]
  | succ fuel ih =>
      cases xs with
      | nil => simp [quickselectEvents.loop, quickselect.loop]
      | cons pivot tail =>
          have hpart := partition3Events_time pivot tail
          have hlength := partition3_length pivot tail
          simp only [quickselectEvents.loop, quickselect.loop, time_bind, time_tick,
            partition3Events_ret, partition3_time, hpart]
          by_cases hbelow : k < (partition3 pivot tail).ret.below.length
          · have hrec := ih (partition3 pivot tail).ret.below k
            simp only [ite_eq_left hbelow]
            omega
          · by_cases hequal : k < (partition3 pivot tail).ret.below.length +
                (partition3 pivot tail).ret.equal.length + 1
            · simp only [ite_eq_right hbelow, ite_eq_left hequal, time_bind, time_tick,
                time_pure]
              omega
            · have hrec := ih (partition3 pivot tail).ret.above
                (k - ((partition3 pivot tail).ret.below.length +
                  (partition3 pivot tail).ret.equal.length + 1))
              simp only [ite_eq_right hbelow, ite_eq_right hequal, time_bind, time_tick]
              omega

/- **Structural events of quickselect.** For every list $L$ of length $n$ over a linear order and
every natural number $k$, quickselect with structural events on $L$ at rank $k$ charges at most
$7c + 17n + 4$ events, where $c$ is the number of comparisons charged by quickselect on $L$ at
rank $k$. -/
theorem quickselectEvents_time (xs : List α) (k : Nat) :
    (quickselectEvents xs k).time ≤ 7 * (quickselect xs k).time + 17 * xs.length + 4 := by
  by_cases hk : k < xs.length
  · have h := quickselectEvents_loop_time xs.length xs k
    simp only [quickselectEvents, quickselect, ite_eq_left hk, time_bind, time_tick]
    omega
  · simp only [quickselectEvents, quickselect, ite_eq_right hk, time_bind, time_tick, time_pure]
    omega

/-! ### Median-of-medians selection -/

/-- **Median-of-medians selection with structural events.** Given a list $L$ over a linear order
and a zero-based rank $k$, this computation charges $|L| + 2$ events for computing $|L|$ and
testing $k < |L|$. If $k \ge |L|$ it returns nothing. Otherwise it charges $|L| + 1$ events for
computing $|L|$ again as the budget of nested calls and runs the following recursion on
$(L, k)$. A call without budget costs $1$ event and returns nothing. A call on a list $Y$ with
rank $r$ charges $|Y| + 3$ events for the call, for computing $|Y|$ and for testing
$|Y| \le 140$. If $|Y| \le 140$ it runs quickselect with structural events on $Y$ at rank $r$.
Otherwise it computes the group medians $M$ of $Y$ with structural events, charges $|M| + 2$
events for computing $\lfloor |M|/2 \rfloor$, recursively selects the entry of $M$ at that rank
and charges $1$ event for inspecting the result, returning nothing if there is none. Given a
pivot $x$, it forms the three-way partition of $Y$ around $x$ with structural events, with
blocks $B$, $E$ and $A$, and charges $|B| + 2$ events for computing $|B|$ and testing $r < |B|$.
If $r < |B|$ it recurses on $B$ with rank $r$. Otherwise it charges $|B| + |E| + 4$ events for
computing $|B| + |E|$ and testing $r < |B| + |E|$; if that holds it charges $1$ more event and
returns $x$, and otherwise it charges $|B| + |E| + 4$ more events for computing
$r - (|B| + |E|)$ and recurses on $A$ with that rank. -/
def medianOfMediansEvents (xs : List α) (k : Nat) : TimeM Nat (Option α) :=
  let rec loop : Nat → List α → Nat → TimeM Nat (Option α)
    | 0, _, _ => do
        -- enter the call
        TimeM.tick 1
        pure none
    | fuel + 1, ys, rank => do
        -- enter the call, compute the length of the list and compare it with `140`
        TimeM.tick (ys.length + 3)
        if ys.length ≤ 140 then quickselectEvents ys rank else do
          let medians ← medianOfMediansGroupsEvents ys
          -- compute the number of medians and halve it
          TimeM.tick (medians.length + 2)
          let pivot ← loop fuel medians (medians.length / 2)
          -- inspect the pivot
          TimeM.tick 1
          match pivot with
          | none => pure none
          | some x => do
              let parts ← partition3Events x ys
              -- compute the length of the lower block and compare the rank with it
              TimeM.tick (parts.below.length + 2)
              if rank < parts.below.length then
                loop fuel parts.below rank
              else do
                -- compute the lengths of the lower and equal blocks, add them, compare
                TimeM.tick (parts.below.length + parts.equal.length + 4)
                if rank < parts.below.length + parts.equal.length then do
                  -- build `some x`
                  TimeM.tick 1
                  pure (some x)
                else do
                  -- recompute that sum and subtract it from the rank
                  TimeM.tick (parts.below.length + parts.equal.length + 4)
                  loop fuel parts.above (rank - (parts.below.length + parts.equal.length))
  do
    -- compute the length of the input and compare the rank with it
    TimeM.tick (xs.length + 2)
    if k < xs.length then do
      -- compute the length again for the budget of nested calls
      TimeM.tick (xs.length + 1)
      loop xs.length xs k
    else pure none

private theorem medianOfMediansEvents_loop_ret (fuel : Nat) :
    ∀ (ys : List α) (rank : Nat),
      (medianOfMediansEvents.loop fuel ys rank).ret =
        (medianOfMedians.loop fuel ys rank).ret := by
  induction fuel with
  | zero => intro ys rank; rfl
  | succ fuel ih =>
      intro ys rank
      by_cases hbase : ys.length ≤ 140
      · simp only [medianOfMediansEvents.loop, medianOfMedians.loop, ret_bind,
          ite_eq_left hbase, quickselectEvents_ret]
      · simp only [medianOfMediansEvents.loop, medianOfMedians.loop, ret_bind,
          ite_eq_right hbase, medianOfMediansGroupsEvents_ret, ih]
        cases (medianOfMedians.loop fuel (medianOfMediansGroups ys).ret
            ((medianOfMediansGroups ys).ret.length / 2)).ret with
        | none => rfl
        | some x =>
            simp only [ret_bind, partition3Events_ret]
            by_cases hbelow : rank < (partition3 x ys).ret.below.length
            · simp only [ite_eq_left hbelow, ih]
            · by_cases hequal : rank < (partition3 x ys).ret.below.length +
                  (partition3 x ys).ret.equal.length
              · simp [ite_eq_right hbelow, ite_eq_left hequal]
              · simp [ite_eq_right hbelow, ite_eq_right hequal, ih]

/-- **Metered median-of-medians selection returns median-of-medians selection.** For every list
$L$ over a linear order and every natural number $k$, median-of-medians selection with
structural events on $L$ at rank $k$ returns the same result as median-of-medians selection on
$L$ at rank $k$. -/
theorem medianOfMediansEvents_ret (xs : List α) (k : Nat) :
    (medianOfMediansEvents xs k).ret = (medianOfMedians xs k).ret := by
  by_cases hk : k < xs.length
  · simp [medianOfMediansEvents, medianOfMedians, hk, medianOfMediansEvents_loop_ret]
  · simp [medianOfMediansEvents, medianOfMedians, hk]

private theorem medianOfMediansEvents_loop_time (fuel : Nat) :
    ∀ (ys : List α) (rank : Nat),
      (medianOfMediansEvents.loop fuel ys rank).time ≤
        41 * (medianOfMedians.loop fuel ys rank).time + 2527 := by
  induction fuel with
  | zero => intro ys rank; simp [medianOfMediansEvents.loop, medianOfMedians.loop]
  | succ fuel ih =>
      intro ys rank
      by_cases hbase : ys.length ≤ 140
      · have hquick := quickselectEvents_time ys rank
        simp only [medianOfMediansEvents.loop, medianOfMedians.loop, time_bind, time_tick,
          ite_eq_left hbase]
        omega
      · have hgroupsEvents := medianOfMediansGroupsEvents_time ys
        have hgroups := medianOfMediansGroups_length_le_time ys
        have hcount := medianOfMediansGroups_length ys
        have hmedians := ih (medianOfMediansGroups ys).ret
          ((medianOfMediansGroups ys).ret.length / 2)
        have hpivotRet := medianOfMediansEvents_loop_ret fuel (medianOfMediansGroups ys).ret
          ((medianOfMediansGroups ys).ret.length / 2)
        simp only [medianOfMediansEvents.loop, medianOfMedians.loop, time_bind, time_tick,
          ite_eq_right hbase, medianOfMediansGroupsEvents_ret, hpivotRet]
        cases (medianOfMedians.loop fuel (medianOfMediansGroups ys).ret
            ((medianOfMediansGroups ys).ret.length / 2)).ret with
        | none =>
            simp only [time_pure]
            omega
        | some x =>
            have hpart := partition3Events_time x ys
            have hlength := partition3_length x ys
            simp only [time_bind, time_tick, partition3Events_ret, partition3_time, hpart]
            by_cases hbelow : rank < (partition3 x ys).ret.below.length
            · have hrec := ih (partition3 x ys).ret.below rank
              simp only [ite_eq_left hbelow]
              omega
            · by_cases hequal : rank < (partition3 x ys).ret.below.length +
                  (partition3 x ys).ret.equal.length
              · simp only [ite_eq_right hbelow, ite_eq_left hequal, time_bind, time_tick,
                  time_pure]
                omega
              · have hrec := ih (partition3 x ys).ret.above
                  (rank - ((partition3 x ys).ret.below.length +
                    (partition3 x ys).ret.equal.length))
                simp only [ite_eq_right hbelow, ite_eq_right hequal, time_bind, time_tick]
                omega

/- **Structural events of median-of-medians selection are dominated by its comparisons.** For
every list $L$ of length $n$ over a linear order and every natural number $k$,
median-of-medians selection with structural events on $L$ at rank $k$ charges at most
$41c + 2n + 2530$ events, where $c$ is the number of comparisons charged by median-of-medians
selection on $L$ at rank $k$. -/
theorem medianOfMediansEvents_time_le_comparisons (xs : List α) (k : Nat) :
    (medianOfMediansEvents xs k).time ≤
      41 * (medianOfMedians xs k).time + 2 * xs.length + 2530 := by
  by_cases hk : k < xs.length
  · have h := medianOfMediansEvents_loop_time xs.length xs k
    simp only [medianOfMediansEvents, medianOfMedians, ite_eq_left hk, time_bind, time_tick]
    omega
  · simp only [medianOfMediansEvents, medianOfMedians, ite_eq_right hk, time_bind, time_tick,
      time_pure]
    omega

/-- **Median-of-medians selection makes linearly many structural events.** For every list $L$
of length $n$ over a linear order and every natural number $k$, median-of-medians selection with
structural events on $L$ at rank $k$ charges at most $3282n + 2530$ events, where $n$ counts
repeated entries. Events count comparisons, visited and built list cells, partition records,
array operations, natural-number tests and operations, and calls; they are not a RAM or
machine-time cost. -/
theorem medianOfMediansEvents_time (xs : List α) (k : Nat) :
    (medianOfMediansEvents xs k).time ≤ 3282 * xs.length + 2530 := by
  have h := medianOfMediansEvents_time_le_comparisons xs k
  have hcomparisons := medianOfMedians_time xs k
  omega

/- **Linear structural events on nonempty lists.** For every nonempty list $L$ of length $n$
over a linear order and every natural number $k$, median-of-medians selection with structural
events on $L$ at rank $k$ charges at most $5812n$ events. -/
theorem medianOfMediansEvents_time_of_ne_nil (xs : List α) (k : Nat) (hxs : xs ≠ []) :
    (medianOfMediansEvents xs k).time ≤ 5812 * xs.length := by
  have h := medianOfMediansEvents_time xs k
  have hpos := List.length_pos_of_ne_nil hxs
  omega

/-! ### Every comparison is an event -/

private theorem insertionSortInsert_time_le_events (a : α) (xs : List α) :
    (insertionSortInsert a xs).time ≤ (insertionSortInsertEvents a xs).time := by
  induction xs with
  | nil => simp [insertionSortInsert, insertionSortInsertEvents]
  | cons b xs ih =>
      by_cases h : a ≤ b
      · simp [insertionSortInsert, insertionSortInsertEvents, compareLE, TimeM.bind, h]
      · simp [insertionSortInsert, insertionSortInsertEvents, compareLE, TimeM.bind, h]
        omega

private theorem insertionSort_time_le_events (xs : List α) :
    (insertionSort xs).time ≤ (insertionSortEvents xs).time := by
  induction xs with
  | nil => simp [insertionSort, insertionSortEvents]
  | cons a xs ih =>
      have hinsert := insertionSortInsert_time_le_events a (insertionSort xs).ret
      simp only [insertionSort, insertionSortEvents, TimeM.bind, time_bind, time_tick,
        insertionSortEvents_ret]
      omega

private theorem medianOfMediansGroups_loop_time_le_events (groups : List (List α)) :
    (medianOfMediansGroups.loop groups).time ≤
      (medianOfMediansGroupsEvents.loop groups).time := by
  induction groups with
  | nil => simp [medianOfMediansGroups.loop, medianOfMediansGroupsEvents.loop]
  | cons group groups ih =>
      have hsort := insertionSort_time_le_events group
      simp only [medianOfMediansGroups.loop, medianOfMediansGroupsEvents.loop, time_bind,
        time_tick]
      split <;> split <;> simp only [time_pure, time_bind, time_tick] <;> omega

private theorem medianOfMediansGroups_time_le_events (xs : List α) :
    (medianOfMediansGroups xs).time ≤ (medianOfMediansGroupsEvents xs).time := by
  have h := medianOfMediansGroups_loop_time_le_events (xs.toChunks 5)
  simp only [medianOfMediansGroupsEvents, time_bind, toChunksEvents_ret]
  change (medianOfMediansGroups.loop (xs.toChunks 5)).time ≤ _
  omega

private theorem quickselect_loop_time_le_events (fuel : Nat) (xs : List α) (k : Nat) :
    (quickselect.loop fuel xs k).time ≤ (quickselectEvents.loop fuel xs k).time := by
  induction fuel generalizing xs k with
  | zero => simp [quickselect.loop, quickselectEvents.loop]
  | succ fuel ih =>
      cases xs with
      | nil => simp [quickselect.loop, quickselectEvents.loop]
      | cons pivot tail =>
          have hpart := partition3Events_time pivot tail
          simp only [quickselect.loop, quickselectEvents.loop, time_bind, time_tick,
            partition3Events_ret, partition3_time, hpart]
          by_cases hbelow : k < (partition3 pivot tail).ret.below.length
          · have hrec := ih (partition3 pivot tail).ret.below k
            simp only [ite_eq_left hbelow]
            omega
          · by_cases hequal : k < (partition3 pivot tail).ret.below.length +
                (partition3 pivot tail).ret.equal.length + 1
            · simp only [ite_eq_right hbelow, ite_eq_left hequal, time_bind, time_tick,
                time_pure]
              omega
            · have hrec := ih (partition3 pivot tail).ret.above
                (k - ((partition3 pivot tail).ret.below.length +
                  (partition3 pivot tail).ret.equal.length + 1))
              simp only [ite_eq_right hbelow, ite_eq_right hequal, time_bind, time_tick]
              omega

private theorem quickselect_time_le_events (xs : List α) (k : Nat) :
    (quickselect xs k).time ≤ (quickselectEvents xs k).time := by
  by_cases hk : k < xs.length
  · have h := quickselect_loop_time_le_events xs.length xs k
    simp only [quickselect, quickselectEvents, ite_eq_left hk, time_bind, time_tick]
    omega
  · simp only [quickselect, quickselectEvents, ite_eq_right hk, time_bind, time_tick,
      time_pure]
    omega

private theorem medianOfMedians_loop_time_le_events (fuel : Nat) :
    ∀ (ys : List α) (rank : Nat),
      (medianOfMedians.loop fuel ys rank).time ≤
        (medianOfMediansEvents.loop fuel ys rank).time := by
  induction fuel with
  | zero => intro ys rank; simp [medianOfMedians.loop, medianOfMediansEvents.loop]
  | succ fuel ih =>
      intro ys rank
      by_cases hbase : ys.length ≤ 140
      · have hquick := quickselect_time_le_events ys rank
        simp only [medianOfMedians.loop, medianOfMediansEvents.loop, time_bind, time_tick,
          ite_eq_left hbase]
        omega
      · have hgroups := medianOfMediansGroups_time_le_events ys
        have hmedians := ih (medianOfMediansGroups ys).ret
          ((medianOfMediansGroups ys).ret.length / 2)
        have hpivotRet := medianOfMediansEvents_loop_ret fuel (medianOfMediansGroups ys).ret
          ((medianOfMediansGroups ys).ret.length / 2)
        simp only [medianOfMedians.loop, medianOfMediansEvents.loop, time_bind, time_tick,
          ite_eq_right hbase, medianOfMediansGroupsEvents_ret, hpivotRet]
        cases (medianOfMedians.loop fuel (medianOfMediansGroups ys).ret
            ((medianOfMediansGroups ys).ret.length / 2)).ret with
        | none =>
            simp only [time_pure]
            omega
        | some x =>
            have hpart := partition3Events_time x ys
            simp only [time_bind, time_tick, partition3Events_ret, partition3_time, hpart]
            by_cases hbelow : rank < (partition3 x ys).ret.below.length
            · have hrec := ih (partition3 x ys).ret.below rank
              simp only [ite_eq_left hbelow]
              omega
            · by_cases hequal : rank < (partition3 x ys).ret.below.length +
                  (partition3 x ys).ret.equal.length
              · simp only [ite_eq_right hbelow, ite_eq_left hequal, time_bind, time_tick,
                  time_pure]
                omega
              · have hrec := ih (partition3 x ys).ret.above
                  (rank - ((partition3 x ys).ret.below.length +
                    (partition3 x ys).ret.equal.length))
                simp only [ite_eq_right hbelow, ite_eq_right hequal, time_bind, time_tick]
                omega

/-- **Every comparison of median-of-medians selection is a structural event.** For every list $L$
over a linear order and every natural number $k$, the number of comparisons charged by
median-of-medians selection on $L$ at rank $k$ is at most the number of structural events
charged by median-of-medians selection with structural events on $L$ at rank $k$. -/
theorem medianOfMedians_time_le_events (xs : List α) (k : Nat) :
    (medianOfMedians xs k).time ≤ (medianOfMediansEvents xs k).time := by
  by_cases hk : k < xs.length
  · have h := medianOfMedians_loop_time_le_events xs.length xs k
    simp only [medianOfMedians, medianOfMediansEvents, ite_eq_left hk, time_bind, time_tick]
    omega
  · simp only [medianOfMedians, medianOfMediansEvents, ite_eq_right hk, time_bind, time_tick,
      time_pure]
    omega

end Cslib.Algorithms.Lean.TimeM
