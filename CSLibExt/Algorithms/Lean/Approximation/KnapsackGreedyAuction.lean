/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.KnapsackAuction
public import MathlibExt.GameTheory.MechanismDesign.CriticalBid
public import MathlibExt.GameTheory.Mechanisms.Myerson
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.List.Sort

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# The greedy knapsack auction: a 2-approximation with monotone allocation

A knapsack auction has `n` bidders with public weights `w i ∈ ℕ`, a public capacity `W ∈ ℕ` and
reported bids `b i ≥ 0` in a linearly ordered commutative semiring `α` (for example `ℕ`, `ℚ` or
`ℝ`). The greedy mechanism of Roughgarden's Lecture 4, Section 2.2 is implemented literally
(`allocation`):

1. sort the bidders by decreasing density `b i / w i` (`densityOrder`), comparing densities by
   cross-multiplication and breaking equal densities by the smaller index (`Precedes`);
2. scan the sorted list and accept bidders while they fit, stopping at the first one that does
   not (`scan`); this is the maximal fitting prefix (`greedyPrefix`);
3. return the prefix if its total bid is at least the highest bid, and otherwise the singleton
   of the highest bidder, the first one in index order among equal bids (`List.argmax`).

With strictly positive weights:

* `mem_greedyPrefix_iff`: a bidder is in the prefix exactly when it and all bidders of higher
  priority fit together.
* `allocation_feasible`: the allocation is feasible when every bidder fits on its own.
* `sum_le_two_mul_allocation`, `feasible_and_two_approx`: **Theorem 2.1.** For nonnegative
  bids, every feasible set has total bid at most twice that of the allocation. The proof is an
  exchange argument on the actual sorted order around the first bidder that does not fit; no
  fractional relaxation or fractional-optimality hypothesis is used. The bound does not need
  individual fit; feasibility of the output does.
* `mem_allocation_mono`: the allocation is monotone in each bidder's own nonnegative bid.
* `dsic`: with winners paying their critical bid, `CriticalBid.payment` over the actual
  allocation's winning reports `CriticalBid.winningReports`, the real-valued mechanism satisfies
  root `DSIC` (an instance of `CriticalBid.dsic` from the monotonicity above). At a true value
  equal to the critical bid, truthful utility is zero whether or not the bidder wins the tie.
* `two_mul_allocation_ge_value`: for natural bids, the greedy welfare is at least half the value
  of the exact dynamic program of `KnapsackAuction`.

## References

* T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford, Fall 2013, Lecture 4,
  Section 2.2, Theorem 2.1, and Exercise 18 (monotonicity of the greedy allocation); Lecture 3,
  Theorem 4.3 (Myerson's lemma).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Approximation.KnapsackGreedyAuction

open Finset

variable {α : Type*} [CommSemiring α] [LinearOrder α] [IsStrictOrderedRing α] {n : ℕ}

/-! ### The density order -/

/-- **Density priority.** Bidder `i` precedes bidder `j` when `b i / w i > b j / w j`, compared as
`b j * w i < b i * w j`, or the densities are equal and `i < j`. -/
def Precedes (w : Fin n → ℕ) (b : Fin n → α) (i j : Fin n) : Prop :=
  b j * (w i : α) < b i * (w j : α) ∨ (b j * (w i : α) = b i * (w j : α) ∧ i < j)

instance (w : Fin n → ℕ) (b : Fin n → α) : DecidableRel (Precedes w b) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- Insert `a` before the first entry `x` with `r a x`. A reducible copy of
`List.orderedInsert`, so that concrete instances evaluate by `decide` in downstream modules. -/
def orderedInsert {β : Type*} (r : β → β → Prop) [DecidableRel r] (a : β) : List β → List β
  | [] => [a]
  | x :: l => if r a x then a :: x :: l else x :: orderedInsert r a l

/-- Insertion sort; a reducible copy of `List.insertionSort` (`insertionSort_eq`). -/
def insertionSort {β : Type*} (r : β → β → Prop) [DecidableRel r] : List β → List β
  | [] => []
  | x :: l => orderedInsert r x (insertionSort r l)

theorem orderedInsert_eq {β : Type*} (r : β → β → Prop) [DecidableRel r] (a : β) :
    ∀ l : List β, orderedInsert r a l = l.orderedInsert r a
  | [] => by simp [orderedInsert]
  | x :: l => by
      simp only [orderedInsert, List.orderedInsert_cons, orderedInsert_eq r a l]

theorem insertionSort_eq {β : Type*} (r : β → β → Prop) [DecidableRel r] :
    ∀ l : List β, insertionSort r l = l.insertionSort r
  | [] => by simp [insertionSort]
  | x :: l => by
      simp only [insertionSort, List.insertionSort_cons, insertionSort_eq r l, orderedInsert_eq]

/-- **Density order.** The bidders sorted by `Precedes`, by insertion sort. -/
def densityOrder (w : Fin n → ℕ) (b : Fin n → α) : List (Fin n) :=
  insertionSort (fun i j => ¬ Precedes w b j i) (List.finRange n)

/-- **Stop-at-first-failure scan.** Accept list entries while they fit in the remaining
capacity; stop at the first entry that does not fit. -/
def scan (w : Fin n → ℕ) : ℕ → List (Fin n) → List (Fin n)
  | _, [] => []
  | r, i :: l => if w i ≤ r then i :: scan w (r - w i) l else []

/-- **Greedy prefix.** The bidders accepted by scanning the density order with capacity `W`. -/
def greedyPrefix (w : Fin n → ℕ) (b : Fin n → α) (W : ℕ) : Finset (Fin n) :=
  (scan w W (densityOrder w b)).toFinset

/-- **Highest bidder**, the first in index order among equal highest bids. -/
def highestBidder (b : Fin n → α) : Option (Fin n) := (List.finRange n).argmax b

/-- **Greedy knapsack auction allocation.** The greedy prefix if its total bid is at least the
highest bid; otherwise the highest bidder alone. -/
def allocation (w : Fin n → ℕ) (b : Fin n → α) (W : ℕ) : Finset (Fin n) :=
  match highestBidder b with
  | none => greedyPrefix w b W
  | some k => if b k ≤ ∑ i ∈ greedyPrefix w b W, b i then greedyPrefix w b W else {k}

/-- Total weight of the bidders of higher priority than `i`. -/
def predWeight (w : Fin n → ℕ) (b : Fin n → α) (i : Fin n) : ℕ :=
  ∑ j ∈ univ.filter (fun j => Precedes w b j i), w j

section OrderFacts

variable {w : Fin n → ℕ} {b : Fin n → α}

omit [IsStrictOrderedRing α] in
theorem precedes_irrefl (i : Fin n) : ¬ Precedes w b i i := by
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h

omit [IsStrictOrderedRing α] in
theorem precedes_asymm {i j : Fin n} (h : Precedes w b i j) : ¬ Precedes w b j i := by
  rcases h with h | ⟨h, hij⟩ <;> rintro (h' | ⟨h', hji⟩)
  · exact lt_asymm h h'
  · exact (ne_of_lt h) h'.symm
  · exact (ne_of_lt h') h.symm
  · exact lt_asymm hij hji

omit [IsStrictOrderedRing α] in
theorem precedes_trichotomous (i j : Fin n) :
    Precedes w b i j ∨ i = j ∨ Precedes w b j i := by
  rcases lt_trichotomy (b j * (w i : α)) (b i * (w j : α)) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy i j with hij | hij | hij
    · exact Or.inl (Or.inr ⟨h, hij⟩)
    · exact Or.inr (Or.inl hij)
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, hij⟩))
  · exact Or.inr (Or.inr (Or.inl h))

private theorem cross_le_trans (hw : ∀ i, 0 < w i) {x y z : Fin n}
    (h1 : b y * (w x : α) ≤ b x * (w y : α)) (h2 : b z * (w y : α) ≤ b y * (w z : α)) :
    b z * (w x : α) ≤ b x * (w z : α) := by
  have hx : (0 : α) ≤ w x := Nat.cast_nonneg _
  have hy : (0 : α) < w y := Nat.cast_pos.mpr (hw y)
  have hz : (0 : α) ≤ w z := Nat.cast_nonneg _
  have e1 := mul_le_mul_of_nonneg_right h1 hz
  have e2 := mul_le_mul_of_nonneg_right h2 hx
  refine le_of_mul_le_mul_right ?_ hy
  calc b z * (w x : α) * (w y : α) = b z * (w y : α) * (w x : α) := by ring
    _ ≤ b y * (w z : α) * (w x : α) := e2
    _ = b y * (w x : α) * (w z : α) := by ring
    _ ≤ b x * (w y : α) * (w z : α) := e1
    _ = b x * (w z : α) * (w y : α) := by ring

private theorem cross_lt_trans_left (hw : ∀ i, 0 < w i) {x y z : Fin n}
    (h1 : b y * (w x : α) < b x * (w y : α)) (h2 : b z * (w y : α) ≤ b y * (w z : α)) :
    b z * (w x : α) < b x * (w z : α) := by
  have hx : (0 : α) ≤ w x := Nat.cast_nonneg _
  have hy : (0 : α) ≤ w y := Nat.cast_nonneg _
  have hz : (0 : α) < w z := Nat.cast_pos.mpr (hw z)
  have e1 := mul_lt_mul_of_pos_right h1 hz
  have e2 := mul_le_mul_of_nonneg_right h2 hx
  refine lt_of_mul_lt_mul_right ?_ hy
  calc b z * (w x : α) * (w y : α) = b z * (w y : α) * (w x : α) := by ring
    _ ≤ b y * (w z : α) * (w x : α) := e2
    _ = b y * (w x : α) * (w z : α) := by ring
    _ < b x * (w y : α) * (w z : α) := e1
    _ = b x * (w z : α) * (w y : α) := by ring

private theorem cross_lt_trans_right (hw : ∀ i, 0 < w i) {x y z : Fin n}
    (h1 : b y * (w x : α) ≤ b x * (w y : α)) (h2 : b z * (w y : α) < b y * (w z : α)) :
    b z * (w x : α) < b x * (w z : α) := by
  have hx : (0 : α) < w x := Nat.cast_pos.mpr (hw x)
  have hy : (0 : α) ≤ w y := Nat.cast_nonneg _
  have hz : (0 : α) ≤ w z := Nat.cast_nonneg _
  have e1 := mul_le_mul_of_nonneg_right h1 hz
  have e2 := mul_lt_mul_of_pos_right h2 hx
  refine lt_of_mul_lt_mul_right ?_ hy
  calc b z * (w x : α) * (w y : α) = b z * (w y : α) * (w x : α) := by ring
    _ < b y * (w z : α) * (w x : α) := e2
    _ = b y * (w x : α) * (w z : α) := by ring
    _ ≤ b x * (w y : α) * (w z : α) := e1
    _ = b x * (w z : α) * (w y : α) := by ring

theorem precedes_trans (hw : ∀ i, 0 < w i) {i j k : Fin n}
    (h1 : Precedes w b i j) (h2 : Precedes w b j k) : Precedes w b i k := by
  rcases h1 with h1 | ⟨h1, hij⟩ <;> rcases h2 with h2 | ⟨h2, hjk⟩
  · exact Or.inl (cross_lt_trans_left hw h1 h2.le)
  · exact Or.inl (cross_lt_trans_left hw h1 h2.le)
  · exact Or.inl (cross_lt_trans_right hw h1.le h2)
  · refine Or.inr ⟨le_antisymm (cross_le_trans hw h1.le h2.le) ?_, hij.trans hjk⟩
    exact cross_le_trans hw (x := k) (y := j) (z := i) h2.symm.le h1.symm.le

omit [IsStrictOrderedRing α] in
/-- Higher priority means density at least as high. -/
theorem cross_le_of_precedes {i j : Fin n} (h : Precedes w b i j) :
    b j * (w i : α) ≤ b i * (w j : α) := by
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

omit [IsStrictOrderedRing α] in
theorem mem_densityOrder (i : Fin n) : i ∈ densityOrder w b := by
  rw [densityOrder, insertionSort_eq]
  exact (List.perm_insertionSort _ _).mem_iff.mpr (List.mem_finRange i)

omit [IsStrictOrderedRing α] in
theorem densityOrder_nodup : (densityOrder w b).Nodup := by
  rw [densityOrder, insertionSort_eq]
  exact (List.perm_insertionSort _ _).nodup_iff.mpr (List.nodup_finRange n)

theorem densityOrder_pairwise (hw : ∀ i, 0 < w i) :
    (densityOrder w b).Pairwise (Precedes w b) := by
  have : Std.Total (fun i j : Fin n => ¬ Precedes w b j i) :=
    ⟨fun i j => by
      by_cases h : Precedes w b j i
      · exact Or.inr (precedes_asymm h)
      · exact Or.inl h⟩
  have : IsTrans (Fin n) (fun i j => ¬ Precedes w b j i) :=
    ⟨fun i j k hij hjk hki => by
      rcases precedes_trichotomous (w := w) (b := b) i j with h | rfl | h
      · exact hjk (precedes_trans hw hki h)
      · exact hjk hki
      · exact hij h⟩
  have hsorted := List.pairwise_insertionSort (fun i j : Fin n => ¬ Precedes w b j i)
    (List.finRange n)
  rw [← insertionSort_eq] at hsorted
  have hnodup : (densityOrder w b).Nodup := densityOrder_nodup
  refine (hsorted.and hnodup).imp ?_
  rintro i j ⟨hji, hij⟩
  rcases precedes_trichotomous (w := w) (b := b) i j with h | h | h
  · exact h
  · exact absurd h hij
  · exact absurd h hji

end OrderFacts

/-! ### The scan -/

theorem mem_scan_iff (w : Fin n → ℕ) (i : Fin n) :
    ∀ (r : ℕ) (L : List (Fin n)),
      i ∈ scan w r L ↔ ∃ l₁ l₂, L = l₁ ++ i :: l₂ ∧ (l₁.map w).sum + w i ≤ r
  | r, [] => by simp [scan]
  | r, a :: l => by
      have ih := mem_scan_iff w i (r - w a) l
      unfold scan
      split
      · rename_i ha
        rw [List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨l₁, l₂, rfl, hs⟩)
          · exact ⟨[], l, rfl, by simpa using ha⟩
          · exact ⟨a :: l₁, l₂, rfl, by simp; omega⟩
        · rintro ⟨l₁, l₂, heq, hs⟩
          rcases l₁ with _ | ⟨x, l₁⟩
          · simp only [List.nil_append, List.cons.injEq] at heq
            exact Or.inl heq.1.symm
          · simp only [List.cons_append, List.cons.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            simp only [List.map_cons, List.sum_cons] at hs
            exact Or.inr ⟨l₁, l₂, rfl, by omega⟩
      · rename_i ha
        simp only [List.not_mem_nil, false_iff]
        rintro ⟨l₁, l₂, heq, hs⟩
        rcases l₁ with _ | ⟨x, l₁⟩
        · simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          simp at hs
          omega
        · simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          simp only [List.map_cons, List.sum_cons] at hs
          omega

theorem scan_sublist (w : Fin n → ℕ) : ∀ (r : ℕ) (L : List (Fin n)), List.Sublist (scan w r L) L
  | _, [] => by simp [scan]
  | r, a :: l => by
      unfold scan
      split
      · exact (scan_sublist w _ l).cons_cons a
      · exact List.nil_sublist _

theorem sum_scan_le (w : Fin n → ℕ) : ∀ (r : ℕ) (L : List (Fin n)),
    ((scan w r L).map w).sum ≤ r
  | _, [] => by simp [scan]
  | r, a :: l => by
      unfold scan
      split
      · have := sum_scan_le w (r - w a) l
        simp only [List.map_cons, List.sum_cons]
        omega
      · simp

/-- The scan either accepts the whole list or stops at an entry `f` that does not fit after the
accepted entries `l₁`. -/
theorem scan_eq_or_stop (w : Fin n → ℕ) : ∀ (r : ℕ) (L : List (Fin n)),
    scan w r L = L ∨ ∃ l₁ f l₂, L = l₁ ++ f :: l₂ ∧ scan w r L = l₁ ∧ r < (l₁.map w).sum + w f
  | _, [] => by simp [scan]
  | r, a :: l => by
      unfold scan
      split
      · rename_i ha
        rcases scan_eq_or_stop w (r - w a) l with h | ⟨l₁, f, l₂, rfl, h, hlt⟩
        · exact Or.inl (by rw [h])
        · refine Or.inr ⟨a :: l₁, f, l₂, rfl, by rw [h], ?_⟩
          simp only [List.map_cons, List.sum_cons]
          omega
      · rename_i ha
        exact Or.inr ⟨[], a, l, rfl, rfl, by simp; omega⟩

/-! ### The greedy prefix -/

section Prefix

variable {w : Fin n → ℕ} {b : Fin n → α}

/-- In a split of the density order at `i`, the entries before `i` are exactly the bidders of
higher priority. -/
theorem toFinset_of_split (hw : ∀ i, 0 < w i) {i : Fin n} {l₁ l₂ : List (Fin n)}
    (h : densityOrder w b = l₁ ++ i :: l₂) :
    l₁.toFinset = univ.filter (fun j => Precedes w b j i) := by
  have hp := densityOrder_pairwise (w := w) (b := b) hw
  rw [h, List.pairwise_append] at hp
  obtain ⟨_, hp2, hp3⟩ := hp
  ext j
  simp only [List.mem_toFinset, mem_filter, mem_univ, true_and]
  constructor
  · intro hj
    exact hp3 j hj i List.mem_cons_self
  · intro hji
    have hmem := mem_densityOrder (w := w) (b := b) j
    rw [h, List.mem_append, List.mem_cons] at hmem
    rcases hmem with hj | rfl | hj
    · exact hj
    · exact absurd hji (precedes_irrefl _)
    · exact absurd (List.rel_of_pairwise_cons hp2 hj) (precedes_asymm hji)

theorem sum_of_split (hw : ∀ i, 0 < w i) {i : Fin n} {l₁ l₂ : List (Fin n)}
    (h : densityOrder w b = l₁ ++ i :: l₂) : (l₁.map w).sum = predWeight w b i := by
  have hnd : l₁.Nodup := by
    have := densityOrder_nodup (w := w) (b := b)
    rw [h] at this
    exact this.sublist (List.sublist_append_left _ _)
  rw [predWeight, ← toFinset_of_split hw h, List.sum_toFinset _ hnd]

/-- **Prefix membership.** A bidder is accepted by the scan exactly when it and all bidders of
higher priority fit together. -/
theorem mem_greedyPrefix_iff (hw : ∀ i, 0 < w i) (W : ℕ) (i : Fin n) :
    i ∈ greedyPrefix w b W ↔ predWeight w b i + w i ≤ W := by
  rw [greedyPrefix, List.mem_toFinset, mem_scan_iff]
  constructor
  · rintro ⟨l₁, l₂, h, hs⟩
    rwa [sum_of_split hw h] at hs
  · intro hs
    obtain ⟨l₁, l₂, h⟩ := List.append_of_mem (mem_densityOrder (w := w) (b := b) i)
    exact ⟨l₁, l₂, h, by rwa [sum_of_split hw h]⟩

omit [IsStrictOrderedRing α] in
theorem greedyPrefix_feasible (W : ℕ) : ∑ i ∈ greedyPrefix w b W, w i ≤ W := by
  have hnd : (scan w W (densityOrder w b)).Nodup :=
    densityOrder_nodup.sublist (scan_sublist w W _)
  rw [greedyPrefix, List.sum_toFinset _ hnd]
  exact sum_scan_le w W _

/-- Either every bidder is in the prefix, or there is a first rejected bidder `f`: the prefix is
the set of bidders of higher priority than `f`, and adding `f` exceeds the capacity. -/
theorem greedyPrefix_eq_univ_or_stop (hw : ∀ i, 0 < w i) (W : ℕ) :
    greedyPrefix w b W = univ ∨ ∃ f, f ∉ greedyPrefix w b W ∧
      greedyPrefix w b W = univ.filter (fun j => Precedes w b j f) ∧
      W < ∑ j ∈ greedyPrefix w b W, w j + w f := by
  rcases scan_eq_or_stop w W (densityOrder w b) with h | ⟨l₁, f, l₂, hsplit, hscan, hlt⟩
  · left
    ext i
    simp [greedyPrefix, h, mem_densityOrder]
  · right
    have hset : greedyPrefix w b W = univ.filter (fun j => Precedes w b j f) := by
      rw [greedyPrefix, hscan, toFinset_of_split hw hsplit]
    refine ⟨f, ?_, hset, ?_⟩
    · rw [hset]
      simp [precedes_irrefl]
    · have hnd : l₁.Nodup := by
        have := densityOrder_nodup (w := w) (b := b)
        rw [hsplit] at this
        exact this.sublist (List.sublist_append_left _ _)
      rw [greedyPrefix, hscan, List.sum_toFinset _ hnd]
      exact hlt

end Prefix

/-! ### Theorem 2.1: feasibility and the factor two -/

section Approximation

variable {w : Fin n → ℕ} {b : Fin n → α}

omit [CommSemiring α] [IsStrictOrderedRing α] in
theorem highestBidder_spec {k : Fin n} (hk : highestBidder b = some k) (j : Fin n) :
    b j ≤ b k :=
  (List.argmax_eq_some_iff.mp hk).2.1 j (List.mem_finRange j)

omit [CommSemiring α] [IsStrictOrderedRing α] in
theorem highestBidder_isSome (i : Fin n) : ∃ k, highestBidder b = some k := by
  rcases h : highestBidder b with _ | k
  · rw [highestBidder, List.argmax_eq_none] at h
    exact absurd (h ▸ List.mem_finRange i) (by simp)
  · exact ⟨k, rfl⟩

omit [IsStrictOrderedRing α] in
/-- **Feasibility.** When every bidder fits on its own, the allocation is feasible. -/
theorem allocation_feasible (W : ℕ) (hfit : ∀ i, w i ≤ W) :
    ∑ i ∈ allocation w b W, w i ≤ W := by
  unfold allocation
  split
  · exact greedyPrefix_feasible W
  · split
    · exact greedyPrefix_feasible W
    · simpa using hfit _

omit [IsStrictOrderedRing α] in
theorem sum_greedyPrefix_le_allocation (W : ℕ) :
    ∑ i ∈ greedyPrefix w b W, b i ≤ ∑ i ∈ allocation w b W, b i := by
  unfold allocation
  split
  · exact le_rfl
  · split
    · exact le_rfl
    · rename_i h
      simp only [sum_singleton]
      exact (lt_of_not_ge h).le

omit [IsStrictOrderedRing α] in
theorem highest_le_allocation (W : ℕ) {k : Fin n} (hk : highestBidder b = some k) :
    b k ≤ ∑ i ∈ allocation w b W, b i := by
  unfold allocation
  rw [hk]
  dsimp only
  split
  · assumption
  · simp

/-- **Exchange bound.** If `f` is the first bidder the scan rejects, every feasible set has total
bid at most that of the prefix plus `f`. Bidders outside the prefix and `f` have density at most
that of `f`; the prefix and `f` together overfill the capacity. -/
theorem sum_le_prefix_add (hw : ∀ i, 0 < w i) (hb : ∀ i, 0 ≤ b i) (W : ℕ) {f : Fin n}
    (hf : f ∉ greedyPrefix w b W)
    (hset : greedyPrefix w b W = univ.filter (fun j => Precedes w b j f))
    (hover : W < ∑ j ∈ greedyPrefix w b W, w j + w f)
    (T : Finset (Fin n)) (hT : ∑ i ∈ T, w i ≤ W) :
    ∑ i ∈ T, b i ≤ ∑ i ∈ greedyPrefix w b W, b i + b f := by
  set G := greedyPrefix w b W
  set Q := insert f G
  have hQb : ∑ i ∈ Q, b i = b f + ∑ i ∈ G, b i := sum_insert hf
  have hQw : ∑ i ∈ Q, w i = w f + ∑ i ∈ G, w i := sum_insert hf
  -- Density bounds around `f`.
  have hin : ∀ j ∈ Q, b f * (w j : α) ≤ b j * (w f : α) := by
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact le_rfl
    · rw [hset, mem_filter] at hj
      exact cross_le_of_precedes hj.2
  have hout : ∀ j ∈ T \ Q, b j * (w f : α) ≤ b f * (w j : α) := by
    intro j hj
    obtain ⟨_, hjQ⟩ := mem_sdiff.mp hj
    have hjf : j ≠ f := fun h => hjQ (h ▸ mem_insert_self _ _)
    have hjG : j ∉ G := fun h => hjQ (mem_insert_of_mem h)
    rcases precedes_trichotomous (w := w) (b := b) f j with h | h | h
    · exact cross_le_of_precedes h
    · exact absurd h.symm hjf
    · exact absurd (by rw [hset]; simp [h]) hjG
  -- Weight comparison of the two differences.
  have hTw := sum_inter_add_sum_sdiff T Q w
  have hQw' := sum_inter_add_sum_sdiff Q T w
  rw [inter_comm Q T] at hQw'
  have hwlt : ∑ j ∈ T \ Q, w j ≤ ∑ j ∈ Q \ T, w j := by omega
  have hwf : (0 : α) < w f := Nat.cast_pos.mpr (hw f)
  have key : ∑ j ∈ T \ Q, b j ≤ ∑ j ∈ Q \ T, b j := by
    refine le_of_mul_le_mul_right ?_ hwf
    calc (∑ j ∈ T \ Q, b j) * (w f : α) = ∑ j ∈ T \ Q, b j * (w f : α) := sum_mul _ _ _
      _ ≤ ∑ j ∈ T \ Q, b f * (w j : α) := sum_le_sum hout
      _ = b f * ((∑ j ∈ T \ Q, w j : ℕ) : α) := by rw [Nat.cast_sum, mul_sum]
      _ ≤ b f * ((∑ j ∈ Q \ T, w j : ℕ) : α) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hwlt) (hb f)
      _ = ∑ j ∈ Q \ T, b f * (w j : α) := by rw [Nat.cast_sum, mul_sum]
      _ ≤ ∑ j ∈ Q \ T, b j * (w f : α) :=
          sum_le_sum fun j hj => hin j (mem_sdiff.mp hj).1
      _ = (∑ j ∈ Q \ T, b j) * (w f : α) := (sum_mul _ _ _).symm
  have hTb := sum_inter_add_sum_sdiff T Q b
  have hQb' := sum_inter_add_sum_sdiff Q T b
  rw [inter_comm Q T] at hQb'
  calc ∑ i ∈ T, b i = ∑ i ∈ T ∩ Q, b i + ∑ i ∈ T \ Q, b i := hTb.symm
    _ ≤ ∑ i ∈ T ∩ Q, b i + ∑ i ∈ Q \ T, b i := add_le_add_right key _
    _ = ∑ i ∈ Q, b i := hQb'
    _ = ∑ i ∈ G, b i + b f := by rw [hQb, add_comm]

/-- **Theorem 2.1 (factor two).** With strictly positive weights and nonnegative bids, every
feasible set of bidders has total bid at most twice the total bid of the greedy allocation. -/
theorem sum_le_two_mul_allocation (hw : ∀ i, 0 < w i) (hb : ∀ i, 0 ≤ b i) (W : ℕ)
    (T : Finset (Fin n)) (hT : ∑ i ∈ T, w i ≤ W) :
    ∑ i ∈ T, b i ≤ 2 * ∑ i ∈ allocation w b W, b i := by
  have hG := sum_greedyPrefix_le_allocation (w := w) (b := b) W
  have hA : 0 ≤ ∑ i ∈ allocation w b W, b i := sum_nonneg fun i _ => hb i
  rcases greedyPrefix_eq_univ_or_stop (w := w) (b := b) hw W with huniv | ⟨f, hf, hset, hover⟩
  · calc ∑ i ∈ T, b i ≤ ∑ i ∈ greedyPrefix w b W, b i := by
          rw [huniv]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ T) fun i _ _ => hb i
      _ ≤ ∑ i ∈ allocation w b W, b i := hG
      _ ≤ 2 * ∑ i ∈ allocation w b W, b i := by rw [two_mul]; exact le_add_of_nonneg_left hA
  · obtain ⟨k, hk⟩ := highestBidder_isSome (b := b) f
    have hfk := highestBidder_spec hk f
    have hk' := highest_le_allocation (w := w) W hk
    calc ∑ i ∈ T, b i ≤ ∑ i ∈ greedyPrefix w b W, b i + b f :=
          sum_le_prefix_add hw hb W hf hset hover T hT
      _ ≤ ∑ i ∈ allocation w b W, b i + ∑ i ∈ allocation w b W, b i :=
          add_le_add hG (hfk.trans hk')
      _ = 2 * ∑ i ∈ allocation w b W, b i := (two_mul _).symm

/-- **Theorem 2.1.** With strictly positive weights that each fit the capacity and nonnegative
bids, the greedy allocation is feasible and its total bid is at least half that of every feasible
set of bidders. -/
theorem feasible_and_two_approx (hw : ∀ i, 0 < w i) (hb : ∀ i, 0 ≤ b i) (W : ℕ)
    (hfit : ∀ i, w i ≤ W) :
    ∑ i ∈ allocation w b W, w i ≤ W ∧
      ∀ T : Finset (Fin n), ∑ i ∈ T, w i ≤ W →
        ∑ i ∈ T, b i ≤ 2 * ∑ i ∈ allocation w b W, b i :=
  ⟨allocation_feasible W hfit, sum_le_two_mul_allocation hw hb W⟩

end Approximation

/-! ### Monotonicity -/

section Monotone

variable {w : Fin n → ℕ} {b : Fin n → α}

omit [IsStrictOrderedRing α] in
private theorem precedes_update_other {i j k : Fin n} {r : α} (hj : j ≠ i) (hk : k ≠ i) :
    Precedes w (Function.update b i r) j k ↔ Precedes w b j k := by
  simp [Precedes, Function.update_of_ne hj, Function.update_of_ne hk]

/-- Raising `i`'s bid keeps `i` ahead of everyone it was ahead of. -/
private theorem precedes_raise_self (hw : ∀ i, 0 < w i) {i j : Fin n} {r r' : α} (hr : r < r')
    (h : Precedes w (Function.update b i r) i j) : Precedes w (Function.update b i r') i j := by
  have hji : j ≠ i := fun hji => precedes_irrefl _ (hji ▸ h)
  have hwj : (0 : α) < w j := Nat.cast_pos.mpr (hw j)
  have hstep : r * (w j : α) < r' * (w j : α) := mul_lt_mul_of_pos_right hr hwj
  simp only [Precedes, Function.update_self, Function.update_of_ne hji] at h ⊢
  rcases h with h | ⟨h, _⟩
  · exact Or.inl (h.trans hstep)
  · exact Or.inl (h ▸ hstep)

/-- Whoever is ahead of `i` after `i` raises its bid was already ahead of it. -/
private theorem precedes_raise_other (hw : ∀ i, 0 < w i) {i j : Fin n} {r r' : α} (hr : r < r')
    (h : Precedes w (Function.update b i r') j i) : Precedes w (Function.update b i r) j i := by
  have hji : j ≠ i := fun hji => precedes_irrefl _ (hji ▸ h)
  rcases precedes_trichotomous (w := w) (b := Function.update b i r) j i with h' | h' | h'
  · exact h'
  · exact absurd h' hji
  · exact absurd h (precedes_asymm (precedes_raise_self hw hr h'))

omit [IsStrictOrderedRing α] in
private theorem precedes_update_swap {i j k : Fin n} {r r' : α} (hj : j ≠ i) (hk : k ≠ i)
    (h : Precedes w (Function.update b i r) j k) : Precedes w (Function.update b i r') j k :=
  (precedes_update_other (b := b) (r := r') hj hk).mpr
    ((precedes_update_other (b := b) (r := r) hj hk).mp h)

/-- If `i` is in the prefix, raising its bid keeps every prefix member in the prefix. -/
private theorem greedyPrefix_subset_raise (hw : ∀ i, 0 < w i) (W : ℕ) {i : Fin n} {r r' : α}
    (hr : r < r') (hi : i ∈ greedyPrefix w (Function.update b i r) W) :
    greedyPrefix w (Function.update b i r) W ⊆ greedyPrefix w (Function.update b i r') W := by
  intro k hk
  rw [mem_greedyPrefix_iff hw] at hk hi ⊢
  by_cases hki : k = i
  · subst hki
    refine le_trans (Nat.add_le_add_right ?_ _) hi
    refine sum_le_sum_of_subset fun j hj => ?_
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact precedes_raise_other hw hr hj
  · rcases precedes_trichotomous (w := w) (b := Function.update b i r) i k with hik | hik | hik
    · refine le_trans (Nat.add_le_add_right ?_ _) hk
      refine sum_le_sum_of_subset fun j hj => ?_
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      by_cases hji : j = i
      · exact hji ▸ hik
      · exact precedes_update_swap hji hki hj
    · exact absurd hik.symm hki
    · -- `k` was ahead of `i`: everything now ahead of `k`, and `k` itself, was ahead of `i`
      -- or is `i`.
      have hsub : insert k (univ.filter fun j => Precedes w (Function.update b i r') j k) ⊆
          insert i (univ.filter fun j => Precedes w (Function.update b i r) j i) := by
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact mem_insert_of_mem (by simpa using hik)
        · simp only [mem_filter, mem_univ, true_and] at hj
          by_cases hji : j = i
          · exact hji ▸ mem_insert_self _ _
          · refine mem_insert_of_mem ?_
            simp only [mem_filter, mem_univ, true_and]
            exact precedes_trans hw (precedes_update_swap hji hki hj) hik
      have hknot : k ∉ univ.filter fun j => Precedes w (Function.update b i r') j k := by
        simp [precedes_irrefl]
      have hinot : i ∉ univ.filter fun j => Precedes w (Function.update b i r) j i := by
        simp [precedes_irrefl]
      have hle := sum_le_sum_of_subset (f := w) hsub
      rw [sum_insert hknot, sum_insert hinot] at hle
      unfold predWeight at hi ⊢
      omega

/-- If `i` leaves the prefix after raising its bid, the new prefix was part of the old one. -/
private theorem greedyPrefix_subset_of_not_mem_raise (hw : ∀ i, 0 < w i) (W : ℕ) {i : Fin n}
    {r r' : α} (hr : r < r') (hi : i ∉ greedyPrefix w (Function.update b i r') W) :
    greedyPrefix w (Function.update b i r') W ⊆ greedyPrefix w (Function.update b i r) W := by
  intro k hk
  have hki : k ≠ i := fun h => hi (h ▸ hk)
  rw [mem_greedyPrefix_iff hw] at hk hi ⊢
  have hk2 : Precedes w (Function.update b i r') k i := by
    rcases precedes_trichotomous (w := w) (b := Function.update b i r') i k with hik | hik | hik
    · exfalso
      apply hi
      have hsub : insert i (univ.filter fun j => Precedes w (Function.update b i r') j i) ⊆
          univ.filter fun j => Precedes w (Function.update b i r') j k := by
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · simpa using hik
        · simp only [mem_filter, mem_univ, true_and] at hj ⊢
          exact precedes_trans hw hj hik
      have hinot : i ∉ univ.filter fun j => Precedes w (Function.update b i r') j i := by
        simp [precedes_irrefl]
      have hle := sum_le_sum_of_subset (f := w) hsub
      rw [sum_insert hinot] at hle
      unfold predWeight at hk ⊢
      omega
    · exact absurd hik.symm hki
    · exact hik
  have hk1 : Precedes w (Function.update b i r) k i := precedes_raise_other hw hr hk2
  refine le_trans (Nat.add_le_add_right ?_ _) hk
  refine sum_le_sum_of_subset fun j hj => ?_
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  by_cases hji : j = i
  · exact absurd (hji ▸ hj) (precedes_asymm hk1)
  · exact precedes_update_swap hji hki hj

omit [LinearOrder α] [IsStrictOrderedRing α] in
private theorem sum_update_of_not_mem' (i : Fin n) (r r' : α) (S : Finset (Fin n))
    (hi : i ∉ S) : ∑ j ∈ S, Function.update b i r' j = ∑ j ∈ S, Function.update b i r j := by
  refine sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp [Function.update_of_ne hji]

/-- **Monotonicity (Exercise 18).** With strictly positive weights and nonnegative bids, if bidder
`i` is allocated with bid `r ≥ 0`, it is still allocated with every larger bid `r'`. -/
theorem mem_allocation_mono (hw : ∀ i, 0 < w i) (hb : ∀ j, 0 ≤ b j) (W : ℕ) {i : Fin n}
    {r r' : α} (hr0 : 0 ≤ r) (hr : r ≤ r') (hi : i ∈ allocation w (Function.update b i r) W) :
    i ∈ allocation w (Function.update b i r') W := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact hi
  set b₁ := Function.update b i r with hb₁
  set b₂ := Function.update b i r' with hb₂
  have hb1 : ∀ j, 0 ≤ b₁ j := fun j => by
    by_cases hj : j = i
    · subst hj; simp [b₁, hr0]
    · simp [b₁, Function.update_of_ne hj, hb j]
  have hb2 : ∀ j, 0 ≤ b₂ j := fun j => by
    by_cases hj : j = i
    · subst hj; simp [b₂, hr0.trans hlt.le]
    · simp [b₂, Function.update_of_ne hj, hb j]
  have hle12 : ∀ j, b₁ j ≤ b₂ j := fun j => by
    by_cases hj : j = i
    · subst hj; simp [b₁, b₂, hlt.le]
    · simp [b₁, b₂, Function.update_of_ne hj]
  obtain ⟨k₁, hk₁⟩ := highestBidder_isSome (b := b₁) i
  obtain ⟨k₂, hk₂⟩ := highestBidder_isSome (b := b₂) i
  unfold allocation at hi ⊢
  rw [hk₁] at hi
  rw [hk₂]
  dsimp only at hi ⊢
  split at hi
  · -- The prefix won before the raise and contained `i`.
    rename_i hwin
    have hsub := greedyPrefix_subset_raise (b := b) hw W hlt hi
    have hi2 := hsub hi
    have hsum : ∑ j ∈ greedyPrefix w b₁ W, b₁ j ≤ ∑ j ∈ greedyPrefix w b₂ W, b₂ j :=
      (sum_le_sum fun j _ => hle12 j).trans
        (sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hb2 j)
    have hcond : b₂ k₂ ≤ ∑ j ∈ greedyPrefix w b₂ W, b₂ j := by
      by_cases hk : k₂ = i
      · subst hk
        exact single_le_sum (fun j _ => hb2 j) hi2
      · have : b₂ k₂ = b₁ k₂ := by simp [b₁, b₂, Function.update_of_ne hk]
        rw [this]
        exact (highestBidder_spec hk₁ k₂).trans (hwin.trans hsum)
    split
    · exact hi2
    · contradiction
  · -- `i` won alone: it was the highest bidder and beat the prefix.
    rename_i hlose
    have hk₁i : i = k₁ := by simpa using hi
    subst hk₁i
    have hk₂i : i = k₂ := by
      by_contra hne
      have h1 := highestBidder_spec hk₂ i
      have h2 := highestBidder_spec hk₁ k₂
      have : b₂ k₂ = b₁ k₂ := by simp [b₁, b₂, Function.update_of_ne (Ne.symm hne)]
      simp only [b₂, b₁, Function.update_self] at h1 h2 this
      rw [this] at h1
      exact absurd (h1.trans h2) (not_le.mpr hlt)
    subst hk₂i
    split
    · rename_i hwin2
      by_contra hnot
      have hsub := greedyPrefix_subset_of_not_mem_raise (b := b) hw W hlt hnot
      have heq := sum_update_of_not_mem' (b := b) i r r' _ hnot
      have hsum : ∑ j ∈ greedyPrefix w b₂ W, b₂ j ≤ ∑ j ∈ greedyPrefix w b₁ W, b₁ j := by
        rw [heq]
        exact sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hb1 j
      simp only [b₁, b₂, Function.update_self] at hlose hwin2 hsum
      exact hlose ((hlt.le.trans hwin2).trans hsum)
    · simp

/-- A bidder whose bid exceeds the total of the other bids is allocated. -/
theorem mem_allocation_of_large (hb : ∀ j, 0 ≤ b j) (W : ℕ) (i : Fin n) {r : α}
    (hr : ∑ j, Function.update b i 0 j < r) : i ∈ allocation w (Function.update b i r) W := by
  set b₂ := Function.update b i r
  have hothers : ∀ S : Finset (Fin n), i ∉ S → ∑ j ∈ S, b₂ j < r := by
    intro S hS
    calc ∑ j ∈ S, b₂ j = ∑ j ∈ S, Function.update b i 0 j :=
          sum_update_of_not_mem' (b := b) i 0 r S hS
      _ ≤ ∑ j, Function.update b i 0 j := by
          refine sum_le_sum_of_subset_of_nonneg (subset_univ S) fun j _ _ => ?_
          by_cases hj : j = i
          · subst hj; simp
          · simp [Function.update_of_ne hj, hb j]
      _ < r := hr
  obtain ⟨k, hk⟩ := highestBidder_isSome (b := b₂) i
  have hki : k = i := by
    by_contra hne
    have h1 := highestBidder_spec hk i
    have h2 := hothers {k} (by simpa [eq_comm] using hne)
    simp only [sum_singleton, b₂, Function.update_self] at h1 h2
    exact absurd h1 (not_le.mpr h2)
  subst hki
  unfold allocation
  rw [hk]
  dsimp only
  split
  · rename_i hwin
    by_contra hnot
    have := hothers _ hnot
    simp only [b₂, Function.update_self] at hwin
    exact absurd hwin (not_le.mpr this)
  · simp

end Monotone

/-! ### Critical payments and DSIC over the reals -/

section Real

open MathlibExt.GameTheory.MechanismDesign

variable {w : Fin n → ℕ}

/-- Whether bidder `i` is allocated under the real-valued bids `b`. -/
noncomputable def wins (w : Fin n → ℕ) (W : ℕ) (b : Fin n → ℝ) (i : Fin n) : Bool :=
  decide (i ∈ allocation w b W)

/-- Allocation indicator of the real-valued greedy mechanism. -/
noncomputable def allocReal (w : Fin n → ℕ) (W : ℕ) (b : Fin n → ℝ) (i : Fin n) : ℝ :=
  if wins w W b i then 1 else 0

/-- **Critical payment.** `CriticalBid.payment` on bidder `i`'s nonnegative winning reports
`CriticalBid.winningReports` at the others' bids: winners pay the infimum, losers nothing. -/
noncomputable def payReal (w : Fin n → ℕ) (W : ℕ) (b : Fin n → ℝ) (i : Fin n) : ℝ :=
  CriticalBid.payment (CriticalBid.winningReports (wins w W) i b) (b i)

/-- Each own-bid slice of the greedy allocation is monotone on nonnegative bids. -/
theorem wins_monotoneOn (hw : ∀ i, 0 < w i) (W : ℕ) (i : Fin n) (b : Fin n → ℝ)
    (hb : ∀ j, 0 ≤ b j) :
    MonotoneOn (fun t => wins w W (Function.update b i t) i) (Set.Ici 0) := by
  intro s hs t _ hst
  by_cases h : i ∈ allocation w (Function.update b i s) W
  · have ht : i ∈ allocation w (Function.update b i t) W := by
      have := mem_allocation_mono hw hb W (Set.mem_Ici.mp hs) hst
        (by simpa only [Function.update_idem] using h)
      simpa only [Function.update_idem] using this
    simp [wins, ht]
  · simp [wins, h]

/-- **DSIC.** With strictly positive public weights, the greedy knapsack auction with critical
payments is dominant-strategy incentive compatible on nonnegative bids: an instance of
`CriticalBid.dsic`. Feasibility additionally needs every bidder to fit alone; otherwise an
oversized highest bidder can be selected as the singleton. -/
theorem dsic (hw : ∀ i, 0 < w i) (W : ℕ) : DSIC (allocReal w W) (payReal w W) :=
  CriticalBid.dsic (wins w W) fun i b hb => wins_monotoneOn hw W i b hb

/-- Through Myerson's lemma (`myerson_monotone`), the DSIC greedy allocation is monotone. -/
theorem allocReal_monotone (hw : ∀ i, 0 < w i) (W : ℕ) (i : Fin n) (bminus : Fin n → ℝ)
    (hbminus : ∀ j, 0 ≤ bminus j) {z z' : ℝ} (hz : 0 ≤ z) (hz' : 0 ≤ z') (hzz : z ≤ z') :
    allocReal w W (Function.update bminus i z) i ≤ allocReal w W (Function.update bminus i z') i :=
  myerson_monotone (dsic hw W) i bminus hbminus hz hz' hzz

/-- Some nonnegative report wins, so the critical bid is an attainable price. -/
theorem winningReports_nonempty {b : Fin n → ℝ} (hb : ∀ j, 0 ≤ b j) (W : ℕ) (i : Fin n) :
    (CriticalBid.winningReports (wins w W) i b).Nonempty := by
  have hsum : 0 ≤ ∑ j, Function.update b i 0 j := sum_nonneg fun j _ => by
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj, hb j]
  refine ⟨∑ j, Function.update b i 0 j + 1, by linarith, ?_⟩
  simpa [wins] using mem_allocation_of_large (w := w) hb W i (lt_add_one _)

/-- **Individual rationality.** Truthful bidding gives nonnegative utility, by
`CriticalBid.individuallyRational_normalized`. -/
theorem utility_truthful_nonneg (W : ℕ) (i : Fin n) (bminus : Fin n → ℝ) {v : ℝ}
    (hv : 0 ≤ v) :
    0 ≤ v * allocReal w W (Function.update bminus i v) i -
      payReal w W (Function.update bminus i v) i := by
  have h := (CriticalBid.individuallyRational_normalized (W :=
    CriticalBid.winningReports (wins w W) i bminus) (fun _ h => h.1) v).1
  have halloc : CriticalBid.allocation (CriticalBid.winningReports (wins w W) i bminus) v =
      allocReal w W (Function.update bminus i v) i := by
    classical
    simp [CriticalBid.allocation, CriticalBid.winningReports, allocReal, hv]
  rw [halloc] at h
  simpa only [payReal, CriticalBid.winningReports_update, Function.update_self] using h

end Real

/-! ### Comparison with the exact dynamic program -/

open Cslib.Algorithms.Lean.TimeM.Knapsack in
/-- For natural-number bids and strictly positive weights, the greedy welfare is at least half the
value computed by the exact dynamic program. -/
theorem two_mul_allocation_ge_value {w : Fin n → ℕ} (hw : ∀ i, 0 < w i) (b : Fin n → ℕ)
    (W : ℕ) : (solve (Auction.market w b) W).ret.value ≤ 2 * ∑ i ∈ allocation w b W, b i := by
  rw [Auction.welfare_eq_value]
  exact sum_le_two_mul_allocation hw (fun _ => Nat.zero_le _) W _
    (Auction.winners_feasible w b W)

end Cslib.Algorithms.Lean.Approximation.KnapsackGreedyAuction
