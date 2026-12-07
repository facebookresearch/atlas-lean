/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Greedy.IdealCache
public import Mathlib.Data.Finset.Card

/-!
# Word accesses of a circular queue

The buffer occupies a contiguous interval of words. Each successful enqueue or dequeue accesses
one element; the head and occupancy are control state, not additional word requests. The buffer
need not start or end on a cache-line boundary. No values are needed to determine its addresses.

## References

* M. Frigo, C. E. Leiserson, H. Prokop and S. Ramachandran, *Cache-Oblivious Algorithms*,
  FOCS 1999, §4, Lemma 5.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.CircularQueueCache

/-- An operation on the element storage of a contiguous circular queue. -/
inductive Op where
  /-- Write at the tail; illegal if the buffer is full. -/
  | enqueue
  /-- Read and advance the head; illegal if the buffer is empty. -/
  | dequeue
  deriving DecidableEq, Repr

/-- A queue with `slots` element locations. `head` is the next location to dequeue and `used`
is its occupancy, which may range from zero to the full capacity. -/
structure State (slots : ℕ) where
  /-- Offset of the first occupied element, or the next insertion when empty. -/
  head : Fin slots
  /-- Number of elements present. The representation permits a full queue. -/
  used : Fin (slots + 1)
  deriving DecidableEq, Repr

variable {slots : ℕ}

/-- For one legal operation, return the accessed offset and the next queue state. If
`used < slots`, an enqueue writes offset `(head + used) % slots` and raises `used` by one. If
`0 < used`, a dequeue reads offset `head`, moves `head` to `(head + 1) % slots` and lowers `used`
by one. Otherwise (overflow or underflow) the result is `none`. Since the tail wraps modulo the
capacity, inserting at the last word can be followed by inserting at the first word. -/
def step (s : State slots) : Op → Option (Fin slots × State slots)
  | .enqueue =>
    if h : s.used.val < slots then
      let tail : Fin slots := ⟨(s.head.val + s.used.val) % slots,
        Nat.mod_lt _ (Nat.zero_lt_of_lt s.head.isLt)⟩
      some (tail, ⟨s.head, ⟨s.used.val + 1, by omega⟩⟩)
    else none
  | .dequeue =>
    if 0 < s.used.val then
      let next : Fin slots := ⟨(s.head.val + 1) % slots,
        Nat.mod_lt _ (Nat.zero_lt_of_lt s.head.isLt)⟩
      some (s.head, ⟨next, ⟨s.used.val - 1, by have := s.used.isLt; omega⟩⟩)
    else none

/-- Requested word addresses in operation order, starting with the queue state `s`: an operation
whose `step` accesses offset `off` contributes the address `base + off`. The result is `none` if
any operation is illegal. -/
def addresses (base : ℕ) (s : State slots) : List Op → Option (List ℕ)
  | [] => some []
  | op :: ops => do
    let (off, next) ← step s op
    let rest ← addresses base next ops
    return (base + off.val) :: rest

/-- Legal traces record exactly one address for each queue operation. -/
theorem length_addresses {base : ℕ} {s : State slots} {ops : List Op} {xs : List ℕ}
    (h : addresses base s ops = some xs) : xs.length = ops.length := by
  induction ops generalizing s xs with
  | nil => simp [addresses] at h; subst xs; rfl
  | cons op ops ih =>
    cases hs : step s op with
    | none => simp [addresses, hs] at h
    | some res =>
      rcases res with ⟨i, t⟩
      cases ht : addresses base t ops with
      | none => simp [addresses, hs, ht] at h
      | some ys =>
        simp [addresses, hs, ht] at h
        subst xs
        simpa using ih ht

/-- Every accessed word lies in the contiguous buffer, regardless of wraparound. -/
theorem mem_addresses {base : ℕ} {s : State slots} {ops : List Op} {xs : List ℕ}
    (h : addresses base s ops = some xs) {x : ℕ} (hx : x ∈ xs) : base ≤ x ∧ x < base + slots := by
  induction ops generalizing s xs with
  | nil => simp [addresses] at h; subst xs; simp at hx
  | cons op ops ih =>
    cases hs : step s op with
    | none => simp [addresses, hs] at h
    | some res =>
      rcases res with ⟨i, t⟩
      cases ht : addresses base t ops with
      | none => simp [addresses, hs, ht] at h
      | some ys =>
        have heq : (base + i.val) :: ys = xs := by simpa [addresses, hs, ht] using h
        rw [← heq] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · have := i.isLt
          omega
        · exact ih ht hx

open OfflineCaching

private theorem misses_when_resident (capacity : ℕ) (blocks : Finset ℕ)
    (hfit : blocks.card ≤ capacity) (requests resident : List ℕ)
    (hr : ∀ x ∈ requests, x ∈ blocks) (hc : ∀ x ∈ resident, x ∈ blocks)
    (hn : resident.Nodup) :
    misses (furthestInFuture capacity requests resident).1 + resident.length ≤ blocks.card := by
  induction requests generalizing resident with
  | nil =>
    rw [furthestInFuture_nil]
    have hs : resident.toFinset ⊆ blocks := fun x hx ↦ hc x (List.mem_toFinset.mp hx)
    simpa [misses, List.toFinset_card_of_nodup hn] using Finset.card_le_card hs
  | cons x xs ih =>
    have hx : x ∈ blocks := hr x (by simp)
    have ht : ∀ y ∈ xs, y ∈ blocks := fun y hy ↦ hr y (List.mem_cons_of_mem _ hy)
    have hs : resident.toFinset ⊆ blocks := fun y hy ↦ hc y (List.mem_toFinset.mp hy)
    have hc' : resident.length ≤ capacity :=
      (List.toFinset_card_of_nodup hn).symm.le.trans ((Finset.card_le_card hs).trans hfit)
    have next := furthestInFuture_cons capacity x xs resident hn hc'
    by_cases hmem : x ∈ resident
    · rw [next.1 hmem]
      simpa [misses, List.countP_cons] using ih resident ht hc hn
    · have hlt : resident.toFinset ⊂ blocks :=
        (Finset.ssubset_iff_of_subset hs).mpr ⟨x, hx, by simpa using hmem⟩
      have hroom : resident.length < capacity := by
        rw [← List.toFinset_card_of_nodup hn]
        exact (Finset.card_lt_card hlt).trans_le hfit
      have hi := ih (x :: resident) ht (fun y hy ↦
        (List.mem_cons.mp hy).elim (fun he ↦ he ▸ hx) (hc y)) (List.nodup_cons.mpr ⟨hmem, hn⟩)
      rw [next.2.2.1 hmem hroom]
      simpa [misses, List.countP_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi

/-- **A queue whose buffer fits in the cache.** If the entire buffer lies in a set of `blocks`
cache lines that fit simultaneously, a legal sequence incurs at most `blocks.card` cold misses,
regardless of its length. In particular, when both lines fit (`2 ≤ cache.lineCapacity`), a buffer
spanning two lines fetches at most two lines. -/
theorem cacheMisses_le_of_buffer_fits (cache : IdealCache.Config) (blocks : Finset ℕ)
    (hfit : blocks.card ≤ cache.lineCapacity) {base : ℕ} {s : State slots} {ops : List Op}
    {xs : List ℕ} (h : addresses base s ops = some xs)
    (hbuffer : ∀ x, base ≤ x → x < base + slots → cache.lineOf x ∈ blocks) :
    cache.cacheMisses xs ≤ blocks.card := by
  have hall : ∀ b ∈ cache.lineRequests xs, b ∈ blocks := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    exact hbuffer x (mem_addresses h hx).1 (mem_addresses h hx).2
  simpa [IdealCache.Config.cacheMisses, IdealCache.Config.run] using
    misses_when_resident cache.lineCapacity blocks hfit (cache.lineRequests xs) [] hall
      (by simp) (by simp)

end Cslib.Algorithms.Lean.CircularQueueCache
