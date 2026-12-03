/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Priority_Queue_Braun/Sorting_Braun.thy` (Archive of Formal Proofs, entry
`Priority_Queue_Braun`, https://www.isa-afp.org/entries/Priority_Queue_Braun.html):
Copyright (c) Tobias Nipkow and Thomas Sewell. All rights reserved.
Licensed under the BSD License of the Archive of Formal Proofs (https://isa-afp.org/LICENSE).
Authors: Tobias Nipkow, Thomas Sewell
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Basic
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Complete
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.PriorityQueue
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sorting with Braun-tree priority queues

Two sorting algorithms via Braun-tree priority queues.

Algorithm A: build a heap by repeated `insert` (`heapOfA`), extract
by merging the children (`listOfA` via `merge`). Algorithm B: build a
heap bottom-up with `heapify` (`heapOfB`), extract by `delMin`
(`listOfB'`). Both produce the input as a sorted list
(`List.Pairwise (· ≤ ·)`) with the same multiset: `listOfA` needs the
heap hypothesis (`sorted_listOfA`), `listOfB'` needs `braun` and heap
(`sorted_listOfB`). `t_sortA` and `t_sortB` are the machine-checked
step-count bounds
(`T_heapOfA xs + tListOfA (heapOfA xs) ≤ 3 * xs.length * (Nat.clog 2 (xs.length + 1) + 1)`
and
`T_heapOfB xs + tListOfB' (heapOfB xs) ≤ 3 * xs.length * (Nat.clog 2 (xs.length + 1) + 3) + 1`),
via the `Nat.clog 2` log bounds and the `Complete` machinery
(`height_acomplete`, `braun_acomplete`).

Reference: T. Nipkow (ed.), *Functional Data Structures and Algorithms*
(ACM Books, 2025; text version of July 27, 2026), Chapter 16.

## Totality and statement style

* Sorting's `merge` (Phase 2, Algorithm A) is a *different* function
  from `ReplaceMin.merge` (which is `delMin2`'s helper); here it is
  `BraunTree.Sorting.merge`, fully qualified
  `Cslib.Algorithms.Lean.BraunTree.Sorting.merge`.
* `heapify` is totalised with `heapify (n+1) [] = (Leaf, [])`, and
  `listOfB` / `tListOfB` are defined by fuel (the fuel is `size t`);
  both totalisations are unreachable on the inputs the lemmas use
  (`n ≤ length xs` / `braun t`, which give
  `size (delMin t) = size t - 1`).
* `BraunTree.T_insert` is the insertion step count: its equations
  agree with the step-count equations up to `+1` commutation.
* `tSiftDown` and `tDelLeft` / `tDelMin` are *not*
  `BraunTree.T_siftDown` / `T_delLeft` / `T_delMin`: Sorting counts
  `tSiftDown (Node Leaf x Leaf) a Leaf = 2` (vs `T_siftDown = 1`)
  and `tDelLeft` counts 2 per level (vs `T_delLeft` 1). They are
  defined here as `tSiftDown`, `tDelLeft`, `tDelMin`.
  `tSiftDown`'s two remaining uncovered inputs
  (`Node Leaf x₁ r₁, a, Leaf` with `r₁` a `Node`, and the
  `Node (Node …) …, a, Leaf` gap) are totalised to `1`; both are
  Braun-impossible (the first unless `r₁ = Leaf`, where the
  `= 2` equation takes precedence), and `tSiftDown_height` proves
  those cases by contradiction from `braun`.
* `set_listOfA` / `set_listOfB` are stated as `Iff`s over `List.Mem`.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean.BraunTree.Sorting

open BraunTree
open BraunTree.Complete




variable {α : Type u} [LinearOrder α] [DecidableLT α] [DecidableLE α] [DecidableEq α]

omit [LinearOrder α] [DecidableLT α] [DecidableLE α] [DecidableEq α] in
/-- `size t = (msetTree t).card`. Used to get `size_heapOfA` from
    `mset_heapOfA`. -/
theorem size_eq_card_msetTree (t : Tree α) :
    size t = (msetTree t).card := by
  induction t with
  | Leaf => rfl
  | Node l a r ihl ihr =>
      simp [size, msetTree, ihl, ihr]

/-! ### Phase 1, Algorithm A: list to tree by repeated `insert` -/

/-- build a heap by repeated `insert`. -/
def heapOfA : List α → Tree α
  | [] => Tree.Leaf
  | a :: as => insert a (heapOfA as)

omit [DecidableLE α] [DecidableEq α] in
/-- The heap built by repeated insertion satisfies the heap invariant. -/
theorem heap_heapOfA (xs : List α) : Heap (heapOfA xs) := by
  induction xs with
  | nil => exact trivial
  | cons a as ih => exact heap_insert a ih

omit [DecidableLE α] [DecidableEq α] in
/-- The heap built by repeated insertion satisfies the Braun invariant. -/
theorem braun_heapOfA (xs : List α) : braun (heapOfA xs) := by
  induction xs with
  | nil => exact trivial
  | cons a as ih => exact braun_insert a ih

omit [DecidableLE α] [DecidableEq α] in
/-- The heap built by repeated insertion contains exactly the elements of the list. -/
theorem mset_heapOfA (xs : List α) :
    msetTree (heapOfA xs) = (xs : Multiset α) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      change msetTree (insert a (heapOfA as)) = ((a :: as : List α) : Multiset α)
      rw [mset_insert, ih]
      rfl

omit [DecidableLE α] [DecidableEq α] in
/-- The heap built by repeated insertion has as many elements as the list. -/
theorem size_heapOfA (xs : List α) : size (heapOfA xs) = xs.length := by
  rw [size_eq_card_msetTree, mset_heapOfA]
  simp

omit [DecidableLE α] [DecidableEq α] in
/-- `insert` never decreases `height`. -/
theorem height_insert_ge {t : Tree α} (x : α) :
    height t ≤ height (insert x t) := by
  induction t generalizing x with
  | Leaf => simp [insert, height]
  | Node l y r ihl ihr =>
      simp only [insert]
      split_ifs with h
      · -- insert x (Node l y r) = Node (insert y r) x l
        -- height = max (height (insert y r)) (height l) + 1 ≥ height l + 1 ≥ ...
        have h1 : height r ≤ height (insert y r) := ihr y
        simp only [height]
        omega
      · have h1 : height r ≤ height (insert x r) := ihr x
        simp only [height]
        omega

omit [DecidableLE α] [DecidableEq α] in
/-- The insertion step count is `T_insert`, bounded by the height plus one. -/
theorem t_insert_height (x : α) (t : Tree α) : T_insert x t ≤ height t + 1 :=
  T_insert_le x t

/-- Time of building a heap by repeated `insert`, summed over the
    list, counting `T_insert` at each step. -/
def T_heapOfA : List α → ℕ
  | [] => 0
  | a :: as => T_insert a (heapOfA as) + T_heapOfA as

omit [DecidableLE α] [DecidableEq α] in
/-- The step count of building a heap by repeated insertion is at most
    the list length times the height plus one. -/
theorem T_heapOfA_bound (xs : List α) :
    T_heapOfA xs ≤ xs.length * (height (heapOfA xs) + 1) := by
  induction xs with
  | nil => simp [T_heapOfA]
  | cons x xs ih =>
      have h1 : T_insert x (heapOfA xs) ≤ height (heapOfA xs) + 1 :=
        T_insert_le x (heapOfA xs)
      have h2 : height (heapOfA xs) ≤ height (heapOfA (x :: xs)) :=
        height_insert_ge x
      simp only [T_heapOfA, List.length_cons]
      have hmul : (xs.length + 1) * (height (heapOfA xs) + 1) =
          xs.length * (height (heapOfA xs) + 1) + (height (heapOfA xs) + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      have h3 : (xs.length + 1) * (height (heapOfA xs) + 1) ≤
          (xs.length + 1) * (height (heapOfA (x :: xs)) + 1) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right h2 1)
      omega


/-! ### Phase 1, Algorithm B: `heapify` -/

/-- `heapify n xs` builds a heap from the first `n` elements of `xs`
    and returns the leftover list; see `heapify_correct` and
    `heapify_snd`. Totalised on `[]` for `n+1`. -/
def heapify : ℕ → List α → Tree α × List α
  | 0, xs => (Tree.Leaf, xs)
  | (_ + 1), [] => (Tree.Leaf, [])
  | (n + 1), (x :: xs) =>
      let (l, ys) := heapify ((n + 1) / 2) xs
      let (r, zs) := heapify (n / 2) ys
      (siftDown l x r, zs)
termination_by n _ => n
decreasing_by all_goals omega

omit [DecidableLT α] [DecidableEq α] in
/-- One-step equation for `heapify` on a non-empty list. -/
theorem heapify_succ_cons (n : ℕ) (x : α) (xs : List α) :
    heapify (n + 1) (x :: xs) =
      let (l, ys) := heapify ((n + 1) / 2) xs
      let (r, zs) := heapify (n / 2) ys
      (siftDown l x r, zs) := by
  simp [heapify]

omit [DecidableLT α] [DecidableEq α] in
/-- `heapify` leaves `xs.drop n` unconsumed: `(heapify n xs).2 = xs.drop n`
    when `n ≤ xs.length`, proved by strong induction on `length xs`. -/
theorem heapify_snd : ∀ (n : ℕ) (xs : List α), n ≤ xs.length →
    (heapify n xs).2 = xs.drop n := by
  suffices H : ∀ (m : ℕ) (n : ℕ) (xs : List α), xs.length = m → n ≤ xs.length →
      (heapify n xs).2 = xs.drop n by
    intro n xs hn
    exact H xs.length n xs rfl hn
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
      intro n xs hlen hn
      cases n with
      | zero => simp [heapify]
      | succ n' =>
          cases xs with
          | nil => simp at hn
          | cons x xs' =>
              have hlencons : (x :: xs').length = xs'.length + 1 := rfl
              have hlen' : xs'.length + 1 = m := hlen
              have hn' : n' ≤ xs'.length := by omega
              have h1le : (n' + 1) / 2 ≤ xs'.length := by omega
              have h1 : (heapify ((n' + 1) / 2) xs').2 = xs'.drop ((n' + 1) / 2) := by
                apply ih xs'.length (by omega) ((n' + 1) / 2) xs' rfl h1le
              cases h1eq : heapify ((n' + 1) / 2) xs' with
              | mk l ys =>
                  have hys : ys = xs'.drop ((n' + 1) / 2) := by
                    have := h1
                    rw [h1eq] at this
                    exact this
                  have hyslen : ys.length = xs'.length - (n' + 1) / 2 := by
                    rw [hys, List.length_drop]
                  have h2le : n' / 2 ≤ ys.length := by omega
                  have h2 : (heapify (n' / 2) ys).2 = ys.drop (n' / 2) := by
                    apply ih ys.length (by omega) (n' / 2) ys rfl h2le
                  rw [heapify_succ_cons, h1eq]
                  dsimp only
                  rw [h2]
                  simp only [List.drop_succ_cons]
                  rw [hys, List.drop_drop]
                  have hdiv : (n' + 1) / 2 + n' / 2 = n' := by omega
                  rw [hdiv]

omit [DecidableLT α] [DecidableEq α] in
/-- Tuple form of `heapify_snd`: if `heapify n xs = (t, ys)` and
    `n ≤ xs.length`, then `ys = xs.drop n`. Used only inside this
    module's induction proofs. -/
theorem heapify_snd_tup {n : ℕ} {xs : List α} {t : Tree α} {ys : List α}
    (h : heapify n xs = (t, ys)) (hn : n ≤ xs.length) : ys = xs.drop n := by
  have h2 := heapify_snd n xs hn
  rw [h] at h2
  exact h2

omit [DecidableLT α] [DecidableEq α] in
/-- Correctness of the `heapify` construction: if `heapify n xs = (t, ys)`
    and `n ≤ xs.length`, then `size t = n`, `Heap t`, `braun t`, and
    `msetTree t` is the multiset of `xs.take n`. Proved by strong
    induction on `n`. -/
theorem heapify_correct : ∀ (n : ℕ) (xs : List α),
    n ≤ xs.length → ∀ (t : Tree α) (ys : List α),
    heapify n xs = (t, ys) →
    size t = n ∧ Heap t ∧ braun t ∧ msetTree t = (xs.take n : Multiset α) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro xs hn t ys hheap
      cases n with
      | zero =>
          have : heapify 0 xs = (Tree.Leaf, xs) := by simp [heapify]
          rw [this] at hheap
          simp only [Prod.mk.injEq] at hheap
          obtain ⟨rfl, rfl⟩ := hheap
          refine ⟨rfl, trivial, trivial, ?_⟩
          simp [msetTree]
      | succ n' =>
          cases xs with
          | nil => simp at hn
          | cons x xs' =>
              have hlencons : (x :: xs').length = xs'.length + 1 := rfl
              have hn' : n' ≤ xs'.length := by omega
              have h1le : (n' + 1) / 2 ≤ xs'.length := by omega
              cases h1eq : heapify ((n' + 1) / 2) xs' with
              | mk t1 ys1 =>
                  have hys : ys1 = xs'.drop ((n' + 1) / 2) :=
                    heapify_snd_tup h1eq h1le
                  have hyslen : ys1.length = xs'.length - (n' + 1) / 2 := by
                    rw [hys, List.length_drop]
                  have h2le : n' / 2 ≤ ys1.length := by omega
                  cases h2eq : heapify (n' / 2) ys1 with
                  | mk t2 ys2 =>
                      have hheap' : heapify (n' + 1) (x :: xs') =
                          (siftDown t1 x t2, ys2) := by
                        rw [heapify_succ_cons, h1eq]
                        dsimp only
                        rw [h2eq]
                      rw [hheap'] at hheap
                      simp only [Prod.mk.injEq] at hheap
                      obtain ⟨rfl, rfl⟩ := hheap
                      have ih1 := ih ((n' + 1) / 2) (by omega) xs' h1le t1 ys1 h1eq
                      have ih2 := ih (n' / 2) (by omega) ys1 h2le t2 ys2 h2eq
                      obtain ⟨hsz1, hhp1, hbr1, hms1⟩ := ih1
                      obtain ⟨hsz2, hhp2, hbr2, hms2⟩ := ih2
                      have hbraunNode : braun (Tree.Node t1 x t2) := by
                        rw [braun_node]
                        refine ⟨?_, hbr1, hbr2⟩
                        omega
                      have htake : (xs'.take ((n' + 1) / 2) : Multiset α) +
                          (ys1.take (n' / 2) : Multiset α) =
                          (xs'.take n' : Multiset α) := by
                        have hdiv : (n' + 1) / 2 + n' / 2 = n' := by omega
                        have htake' : xs'.take n' =
                            xs'.take ((n' + 1) / 2) ++ ys1.take (n' / 2) := by
                          conv_lhs => rw [← hdiv]
                          rw [List.take_add, ← hys]
                        rw [htake']
                        simp
                      refine ⟨?_, heap_siftDown hbraunNode hhp1 hhp2,
                        braun_siftDown hbraunNode, ?_⟩
                      · rw [size_siftDown hbraunNode]
                        omega
                      · rw [mset_siftDown hbraunNode, hms1, hms2]
                        have hrhs : (((x :: xs').take (n' + 1) : List α) : Multiset α) =
                            {x} + ((xs'.take n') : Multiset α) := by simp
                        rw [hrhs, ← htake]

omit [DecidableLT α] [DecidableEq α] in
/-- The heap built by `heapify` satisfies the Braun invariant. -/
theorem braun_heapify {n : ℕ} {xs : List α} (hn : n ≤ xs.length) :
    braun (heapify n xs).1 := by
  cases h : heapify n xs with
  | mk t ys =>
      have hc := heapify_correct n xs hn t ys h
      exact hc.2.2.1

omit [DecidableLT α] [DecidableEq α] in
/-- The heap built by `heapify` satisfies the heap invariant. -/
theorem heap_heapify {n : ℕ} {xs : List α} (hn : n ≤ xs.length) :
    Heap (heapify n xs).1 := by
  cases h : heapify n xs with
  | mk t ys =>
      have hc := heapify_correct n xs hn t ys h
      exact hc.2.1

omit [DecidableLT α] [DecidableEq α] in
/-- The heap built by `heapify` contains exactly the elements taken from the list. -/
theorem mset_heapify {n : ℕ} {xs : List α} (hn : n ≤ xs.length) :
    msetTree (heapify n xs).1 = (xs.take n : Multiset α) := by
  cases h : heapify n xs with
  | mk t ys =>
      have hc := heapify_correct n xs hn t ys h
      exact hc.2.2.2

/-! ### Phase 1, Algorithm B: running time of `heapify` -/

omit [LinearOrder α] [DecidableLT α] [DecidableLE α] [DecidableEq α] in
/-- `braun (Node l a r)` does not mention the root `a`. -/
theorem braun_node_root {l r : Tree α} {a b : α} :
    braun (Tree.Node l a r) ↔ braun (Tree.Node l b r) :=
  Iff.rfl

/-- Step-counting sift-down (Sorting version; see header). The extra
    fourth equation (`Node Leaf x₁ r₁, a, Leaf -> 1`) totalises an input
    left uncovered by the other equations; it is Braun-impossible unless
    `r₁ = Leaf`, where the second equation (`= 2`) takes precedence. -/
def tSiftDown : Tree α → α → Tree α → ℕ
  | .Leaf, _, _ => 1
  | .Node .Leaf _ .Leaf, _, .Leaf => 2
  | .Node l₁ x₁ r₁, a, .Node l₂ x₂ r₂ =>
      if a ≤ x₁ ∧ a ≤ x₂ then 1
      else if x₁ ≤ x₂ then 1 + tSiftDown l₁ a r₁
      else 1 + tSiftDown l₂ a r₂
  | .Node .Leaf _x₁ _r₁, _a, .Leaf => 1
  | .Node (.Node _l₁ _x₁ _r₁) _x₂ _r₂, _a, .Leaf => 1
termination_by l _ r => size l + size r
decreasing_by all_goals simp only [size]; omega

omit [DecidableLT α] [DecidableEq α] in
/-- `tSiftDown l x r ≤ height (Node l x r)` when `Node l x r` is `braun`:
    Sorting's sift-down step count is bounded by the height of the node
    it rebuilds. -/
theorem tSiftDown_height {l : Tree α} {x : α} {r : Tree α}
    (hb : braun (Tree.Node l x r)) : tSiftDown l x r ≤ height (Tree.Node l x r) := by
  induction l, x, r using tSiftDown.induct with
  | case1 x_elem r => simp [tSiftDown, height]
  | case2 a_elem x_elem => simp [tSiftDown, height]
  | case3 l₁ x₁ r₁ a_elem l₂ x₂ r₂ hle => simp [tSiftDown, height, hle]
  | case4 l₁ x₁ r₁ a_elem l₂ x₂ r₂ hle h12 ih =>
      have hbraun1 : braun (Tree.Node l₁ a_elem r₁) := by
        obtain ⟨_, hbl, _⟩ := hb
        exact braun_node_root.mp hbl
      have h1 := ih hbraun1
      simp only [tSiftDown, hle, h12, ite_false, ite_true]
      simp only [height] at h1 ⊢
      omega
  | case5 l₁ x₁ r₁ a_elem l₂ x₂ r₂ hle h12 ih =>
      have hbraun2 : braun (Tree.Node l₂ a_elem r₂) := by
        obtain ⟨_, _, hbr⟩ := hb
        exact braun_node_root.mp hbr
      have h1 := ih hbraun2
      simp only [tSiftDown, hle, h12, ite_false]
      simp only [height] at h1 ⊢
      omega
  | case6 x₁ r₁ a_elem =>
      cases r₁ with
      | Leaf => simp [tSiftDown, height]
      | Node l₁' x₁' r₁' =>
          exfalso
          rw [braun_node] at hb
          simp only [size] at hb
          omega
  | case7 l₁ x₁ r₁ x₂ r₂ a_elem =>
      exfalso
      rw [braun_node] at hb
      simp only [size] at hb
      omega

omit [DecidableLT α] [DecidableEq α] in
/-- Sifting down does not increase the height: `height (siftDown l x r) ≤ height (Node l x r)`
    when `Node l x r` is `braun`. -/
theorem siftDown_height {l : Tree α} {x : α} {r : Tree α}
    (hb : braun (Tree.Node l x r)) :
    height (siftDown l x r) ≤ height (Tree.Node l x r) := by
  induction l, x, r using siftDown.induct with
  | case1 x_elem r => simp [siftDown, height]
  | case2 x₀ a_sub x_elem hle =>
      simp only [siftDown]
      split_ifs
      simp [height]
  | case3 x₀ a_sub x_elem hle =>
      simp only [siftDown]
      split_ifs
      simp [height]
  | case4 l₁ x₁ r₁ x₂ r₂ a_elem hle =>
      exfalso
      rw [braun_node] at hb
      simp only [size] at hb
      omega
  | case5 l₁ x₁ r₁ x₂ r₂ a_elem hle ih =>
      exfalso
      rw [braun_node] at hb
      simp only [size] at hb
      omega
  | case6 l₁ x₁ r₁ a_elem l₂ x₂ r₂ hle => simp [siftDown, height, hle]
  | case7 l₁ x₁ r₁ a_elem l₂ x₂ r₂ hle h12 ih =>
      have hbraun1 : braun (Tree.Node l₁ a_elem r₁) := by
        obtain ⟨_, hbl, _⟩ := hb
        rw [braun_node] at hbl
        exact ⟨hbl.1, hbl.2.1, hbl.2.2⟩
      have h1 := ih hbraun1
      simp only [siftDown, hle, h12, ite_false, ite_true]
      simp only [height] at h1 ⊢
      omega
  | case8 l₁ x₁ r₁ a_elem l₂ x₂ r₂ hle h12 ih =>
      have hbraun2 : braun (Tree.Node l₂ a_elem r₂) := by
        obtain ⟨_, _, hbr⟩ := hb
        rw [braun_node] at hbr
        exact ⟨hbr.1, hbr.2.1, hbr.2.2⟩
      have h1 := ih hbraun2
      simp only [siftDown, hle, h12, ite_false]
      simp only [height] at h1 ⊢
      omega

omit [DecidableLE α] [DecidableEq α] in
/-- `T_heapOfA xs ≤ xs.length * (Nat.clog 2 (xs.length + 1) + 1)`:
    building the insertion heap costs at most one height-plus-one step
    per element, with the height in `Nat.clog 2` form via
    `height_acomplete` and `braun_acomplete`. -/
theorem T_heapOfA_log_bound (xs : List α) :
    T_heapOfA xs ≤ xs.length * (Nat.clog 2 (xs.length + 1) + 1) := by
  have hbound := T_heapOfA_bound xs
  have hheight : height (heapOfA xs) = Nat.clog 2 (xs.length + 1) := by
    have hac : acomplete (heapOfA xs) := braun_acomplete (braun_heapOfA xs)
    have h := height_acomplete hac
    rw [size_heapOfA] at h
    exact h
  rw [hheight] at hbound
  exact hbound
/-- Time of `heapify`: the step count of building a heap bottom-up. -/
def tHeapify : ℕ → List α → ℕ
  | 0, _ => 1
  | (_ + 1), [] => 1
  | (n + 1), (x :: xs) =>
      let (l, ys) := heapify ((n + 1) / 2) xs
      let (r, zs) := heapify (n / 2) ys
      1 + tHeapify ((n + 1) / 2) xs + tHeapify (n / 2) ys + tSiftDown l x r
termination_by n _ => n
decreasing_by all_goals omega

omit [DecidableLT α] [DecidableEq α] in
/-- Step-count bound for `heapify`, proved by strong induction on `n`:
    `tHeapify n xs + height (heapify n xs).1 ≤ 5 * n + 1` when
    `n ≤ xs.length`. It is the bound itself, not an induction
    principle; `t_heapify_bound` drops the height term. -/
theorem t_heapify_induct : ∀ (n : ℕ) (xs : List α), n ≤ xs.length →
    tHeapify n xs + height (heapify n xs).1 ≤ 5 * n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro xs hn
      cases n with
      | zero =>
          simp [tHeapify, heapify]
      | succ n' =>
          cases xs with
          | nil => simp at hn
          | cons x xs' =>
              have hlencons : (x :: xs').length = xs'.length + 1 := rfl
              have hn' : n' ≤ xs'.length := by omega
              have h1le : (n' + 1) / 2 ≤ xs'.length := by omega
              cases h1eq : heapify ((n' + 1) / 2) xs' with
              | mk l ys =>
                  have hys : ys = xs'.drop ((n' + 1) / 2) :=
                    heapify_snd_tup h1eq h1le
                  have hyslen : ys.length = xs'.length - (n' + 1) / 2 := by
                    rw [hys, List.length_drop]
                  have h2le : n' / 2 ≤ ys.length := by omega
                  cases h2eq : heapify (n' / 2) ys with
                  | mk r zs =>
                      have hbraun : braun (Tree.Node l x r) := by
                        have hc1 := heapify_correct ((n' + 1) / 2) xs' h1le l ys h1eq
                        have hc2 := heapify_correct (n' / 2) ys h2le r zs h2eq
                        rw [braun_node]
                        refine ⟨?_, hc1.2.2.1, hc2.2.2.1⟩
                        omega
                      have ih1 := ih ((n' + 1) / 2) (by omega) xs' h1le
                      have ih2 := ih (n' / 2) (by omega) ys h2le
                      rw [h1eq] at ih1
                      rw [h2eq] at ih2
                      dsimp only at ih1 ih2
                      have hts : tSiftDown l x r ≤ height l + 1 := by
                        have h1 := tSiftDown_height hbraun
                        rw [braun_height_node_eq hbraun] at h1
                        omega
                      have hsh : height (siftDown l x r) ≤ height r + 2 := by
                        have h1 := siftDown_height hbraun
                        have h2 := braun_height_node_eq hbraun
                        have h3 := braun_height_l_le hbraun
                        omega
                      have ht : tHeapify (n' + 1) (x :: xs') =
                          1 + tHeapify ((n' + 1) / 2) xs' + tHeapify (n' / 2) ys +
                            tSiftDown l x r := by
                        simp [tHeapify, h1eq, h2eq]
                      have hhep : (heapify (n' + 1) (x :: xs')).1 = siftDown l x r := by
                        rw [heapify_succ_cons, h1eq]
                        dsimp only
                        rw [h2eq]
                      rw [ht, hhep]
                      omega

omit [DecidableLT α] [DecidableEq α] in
/-- Step-count bound for `heapify`: `tHeapify n xs ≤ 5 * n + 1` when `n ≤ xs.length`. -/
theorem t_heapify_bound {n : ℕ} {xs : List α} (hn : n ≤ xs.length) :
    tHeapify n xs ≤ 5 * n + 1 := by
  have h := t_heapify_induct n xs hn
  omega

/-! ### Phase 2, Algorithm A: `merge` and `listOfA` -/

/-- `merge` for extraction (Algorithm A): merge two heaps by comparing
    roots. Unlike `ReplaceMin.merge`, both arguments' elements are kept
    and the result is a heap whenever both arguments are heaps
    (`merge_heap`), with no `braun` hypothesis; the size and height
    bounds (`merge_size`, `merge_height`) need no hypotheses either. -/
def merge : Tree α → Tree α → Tree α
  | .Leaf, r => r
  | l, .Leaf => l
  | .Node l₁ a₁ r₁, .Node l₂ a₂ r₂ =>
      if a₁ ≤ a₂ then Tree.Node (merge l₁ r₁) a₁ (Tree.Node l₂ a₂ r₂)
      else Tree.Node (Tree.Node l₁ a₁ r₁) a₂ (merge l₂ r₂)
termination_by l r => size l + size r
decreasing_by all_goals simp only [size]; omega

omit [DecidableLT α] [DecidableEq α] in
/-- The size of a merge is the sum of the sizes. -/
theorem merge_size (l r : Tree α) :
    size (merge l r) = size l + size r := by
  induction l, r using merge.induct with
  | case1 r => simp [merge, size]
  | case2 l => simp [merge, size]
  | case3 l₁ a₁ r₁ l₂ a₂ r₂ hle ih =>
      simp only [merge, hle, ite_true]
      simp only [size]
      omega
  | case4 l₁ a₁ r₁ l₂ a₂ r₂ hle ih =>
      simp only [merge, hle, ite_false]
      simp only [size]
      omega

omit [DecidableLT α] [DecidableEq α] in
/-- The element set of a merge is the union of the element sets. -/
theorem set_merge (l r : Tree α) :
    setTree (merge l r) = setTree l ∪ setTree r := by
  induction l, r using merge.induct with
  | case1 r => simp [merge, setTree]
  | case2 l => simp [merge, setTree]
  | case3 l₁ a₁ r₁ l₂ a₂ r₂ hle ih =>
      simp only [merge, hle, ite_true]
      ext y
      simp [setTree, ih]
      tauto
  | case4 l₁ a₁ r₁ l₂ a₂ r₂ hle ih =>
      simp only [merge, hle, ite_false]
      ext y
      simp [setTree, ih]
      tauto

omit [DecidableLT α] [DecidableEq α] in
/-- The multiset of a merge is the sum of the multisets. -/
theorem mset_merge_sort (l r : Tree α) :
    msetTree (merge l r) = msetTree l + msetTree r := by
  induction l, r using merge.induct with
  | case1 r => simp [merge, msetTree]
  | case2 l => simp [merge, msetTree]
  | case3 l₁ a₁ r₁ l₂ a₂ r₂ hle ih =>
      simp only [merge, hle, ite_true]
      have m1 : msetTree (Tree.Node (merge l₁ r₁) a₁ (Tree.Node l₂ a₂ r₂))
          = {a₁} + msetTree (merge l₁ r₁) + msetTree (Tree.Node l₂ a₂ r₂) := rfl
      rw [m1, ih]
      have m2 : msetTree (Tree.Node l₁ a₁ r₁) = {a₁} + msetTree l₁ + msetTree r₁ := rfl
      have m3 : msetTree (Tree.Node l₂ a₂ r₂) = {a₂} + msetTree l₂ + msetTree r₂ := rfl
      rw [m2, m3]
      ac_rfl
  | case4 l₁ a₁ r₁ l₂ a₂ r₂ hle ih =>
      simp only [merge, hle, ite_false]
      have m1 : msetTree (Tree.Node (Tree.Node l₁ a₁ r₁) a₂ (merge l₂ r₂))
          = {a₂} + msetTree (Tree.Node l₁ a₁ r₁) + msetTree (merge l₂ r₂) := rfl
      rw [m1, ih]
      have m2 : msetTree (Tree.Node l₁ a₁ r₁) = {a₁} + msetTree l₁ + msetTree r₁ := rfl
      have m3 : msetTree (Tree.Node l₂ a₂ r₂) = {a₂} + msetTree l₂ + msetTree r₂ := rfl
      rw [m2, m3]
      ac_rfl

omit [DecidableLT α] [DecidableEq α] in
/-- Merging two heaps yields a heap: `Heap (merge l r)` when `Heap l` and `Heap r`, with no
    `braun` hypothesis. -/
theorem merge_heap {l r : Tree α} (hl : Heap l) (hr : Heap r) :
    Heap (merge l r) := by
  induction l, r using merge.induct with
  | case1 r => simpa [merge] using hr
  | case2 l => simpa [merge] using hl
  | case3 l₁ a₁ r₁ l₂ a₂ r₂ hle ih =>
      have hhl : Heap (Tree.Node l₁ a₁ r₁) := hl
      rw [heap_node] at hhl
      obtain ⟨_, _, hhl1, hhr1⟩ := hhl
      have hih : Heap (merge l₁ r₁) := ih hhl1 hhr1
      have hmerge : merge (Tree.Node l₁ a₁ r₁) (Tree.Node l₂ a₂ r₂)
          = Tree.Node (merge l₁ r₁) a₁ (Tree.Node l₂ a₂ r₂) := by
        simp [merge, hle]
      rw [hmerge, heap_node]
      refine ⟨?_, ?_, hih, hr⟩
      · intro y hy
        have hy' : y ∈ msetTree (merge l₁ r₁) := hy
        rw [mset_merge_sort] at hy'
        simp only [Multiset.mem_add] at hy'
        rcases hy' with hy1 | hy1
        · exact heap_root_le hl y (by
            rw [show msetTree (Tree.Node l₁ a₁ r₁) = {a₁} + msetTree l₁ + msetTree r₁ from rfl]
            exact (Multiset.mem_add).mpr (Or.inl ((Multiset.mem_add).mpr (Or.inr hy1))))
        · exact heap_root_le hl y (by
            rw [show msetTree (Tree.Node l₁ a₁ r₁) = {a₁} + msetTree l₁ + msetTree r₁ from rfl]
            exact (Multiset.mem_add).mpr (Or.inr hy1))
      · intro y hy
        exact le_trans hle (heap_root_le hr y hy)
  | case4 l₁ a₁ r₁ l₂ a₂ r₂ hle ih =>
      have hhl : Heap (Tree.Node l₁ a₁ r₁) := hl
      rw [heap_node] at hhl
      obtain ⟨_, _, hhl1, hhr1⟩ := hhl
      have hhr : Heap (Tree.Node l₂ a₂ r₂) := hr
      rw [heap_node] at hhr
      obtain ⟨_, _, hhr1, hhr2⟩ := hhr
      have hih : Heap (merge l₂ r₂) := ih hhr1 hhr2
      have hmerge : merge (Tree.Node l₁ a₁ r₁) (Tree.Node l₂ a₂ r₂)
          = Tree.Node (Tree.Node l₁ a₁ r₁) a₂ (merge l₂ r₂) := by
        simp [merge, hle]
      rw [hmerge, heap_node]
      refine ⟨?_, ?_, hl, hih⟩
      · intro y hy
        exact le_trans (le_of_lt (lt_of_not_ge hle)) (heap_root_le hl y hy)
      · intro y hy
        have hy' : y ∈ msetTree (merge l₂ r₂) := hy
        rw [mset_merge_sort] at hy'
        simp only [Multiset.mem_add] at hy'
        rcases hy' with hy1 | hy1
        · exact heap_root_le hr y (by
            rw [show msetTree (Tree.Node l₂ a₂ r₂) = {a₂} + msetTree l₂ + msetTree r₂ from rfl]
            exact (Multiset.mem_add).mpr (Or.inl ((Multiset.mem_add).mpr (Or.inr hy1))))
        · exact heap_root_le hr y (by
            rw [show msetTree (Tree.Node l₂ a₂ r₂) = {a₂} + msetTree l₂ + msetTree r₂ from rfl]
            exact (Multiset.mem_add).mpr (Or.inr hy1))

/-- extract by repeatedly merging children.
    Well-founded on `size t`, since `size (merge l r) = size l + size r`. -/
def listOfA : Tree α → List α
  | .Leaf => []
  | .Node l a r => a :: listOfA (merge l r)
termination_by t => size t
decreasing_by simp only [merge_size, size]; omega

omit [DecidableLT α] [DecidableEq α] in
/-- One-step equation for `listOfA` on a node. -/
theorem listOfA_node (l : Tree α) (a : α) (r : Tree α) :
    listOfA (Tree.Node l a r) = a :: listOfA (merge l r) := by
  simp [listOfA]

omit [DecidableLT α] [DecidableEq α] in
/-- Extraction by repeated merging, at the level of element sets, by
    strong induction on `size t`. Stated as an `Iff` over `List.Mem`
    (the List→Set coercion is not in scope with this file's narrow
    imports). -/
theorem set_listOfA : ∀ (t : Tree α) (y : α),
    y ∈ listOfA t ↔ y ∈ setTree t := by
  intro t
  induction h : size t using Nat.strong_induction_on generalizing t with
  | _ m ih =>
      cases t with
      | Leaf =>
          intro y
          simp [listOfA, setTree]
      | Node l a r =>
          intro y
          have hlt : size (merge l r) < m := by
            have hms := merge_size l r
            have : size (Tree.Node l a r) = m := h
            simp only [size] at this ⊢
            omega
          have h1 := ih (size (merge l r)) hlt (merge l r) rfl
          rw [listOfA_node]
          simp only [List.mem_cons]
          rw [h1 y, set_merge]
          simp only [setTree, Set.mem_union, Set.mem_singleton_iff]
          tauto

omit [DecidableLT α] [DecidableEq α] in
/-- Extraction by repeated merging preserves the multiset, for every `t` and with no hypotheses,
    by strong induction on `size t`. -/
theorem mset_listOfA : ∀ (t : Tree α), ((listOfA t : List α) : Multiset α) = msetTree t := by
  intro t
  induction h : size t using Nat.strong_induction_on generalizing t with
  | _ m ih =>
      cases t with
      | Leaf => simp [listOfA, msetTree]
      | Node l a r =>
          have hlt : size (merge l r) < m := by
            have : size (Tree.Node l a r) = m := h
            have hms := merge_size l r
            simp only [size] at this ⊢
            omega
          have h1 := ih (size (merge l r)) hlt (merge l r) rfl
          rw [mset_merge_sort] at h1
          have m1 : msetTree (Tree.Node l a r) = {a} + msetTree l + msetTree r := rfl
          rw [listOfA_node, m1]
          have hcoe : ((a :: listOfA (merge l r) : List α) : Multiset α) =
              {a} + ((listOfA (merge l r) : List α) : Multiset α) := by simp
          rw [hcoe, h1]
          ac_rfl

omit [DecidableLT α] [DecidableEq α] in
/-- Extraction by repeated merging produces a sorted list:
    `List.Pairwise (· ≤ ·) (listOfA t)` when `Heap t`, with no `braun`
    hypothesis, by strong induction on `size t`. -/
theorem sorted_listOfA : ∀ (t : Tree α), Heap t → List.Pairwise (· ≤ ·) (listOfA t) := by
  intro t
  induction h : size t using Nat.strong_induction_on generalizing t with
  | _ m ih =>
      cases t with
      | Leaf => intro _; simp [listOfA]
      | Node l a r =>
          intro ht
          have htNode : Heap (Tree.Node l a r) := ht
          rw [heap_node] at ht
          obtain ⟨_, _, htl, htr⟩ := ht
          rw [listOfA_node]
          refine List.pairwise_cons.mpr ⟨?_, ?_⟩
          · intro b hb
            have hb' : b ∈ setTree (merge l r) := by
              have hs := set_listOfA (merge l r) b
              exact hs.mp hb
            rw [set_merge] at hb'
            simp only [Set.mem_union] at hb'
            rcases hb' with hb1 | hb1
            · exact heap_root_le htNode b (mem_setTree.mp (by simp [setTree, hb1]))
            · exact heap_root_le htNode b (mem_setTree.mp (by simp [setTree, hb1]))
          · have hlt : size (merge l r) < m := by
              have hms := merge_size l r
              have : size (Tree.Node l a r) = m := h
              simp only [size] at this ⊢
              omega
            exact ih (size (merge l r)) hlt (merge l r) rfl (merge_heap htl htr)

omit [DecidableEq α] in
/-- The list produced by Algorithm A is sorted. -/
theorem sortedA (xs : List α) :
    List.Pairwise (· ≤ ·) (listOfA (heapOfA xs)) :=
  sorted_listOfA (heapOfA xs) (heap_heapOfA xs)

omit [DecidableEq α] in
/-- Algorithm A preserves the multiset. -/
theorem msetA (xs : List α) :
    ((listOfA (heapOfA xs) : List α) : Multiset α) = (xs : Multiset α) := by
  rw [mset_listOfA, mset_heapOfA]

omit [DecidableLT α] [DecidableEq α] in
/-- Height bound for merging two heaps: `height (merge l r) ≤ max (height l) (height r) + 1`,
    for all `l`, `r`, with no hypotheses. -/
theorem merge_height (l r : Tree α) :
    height (merge l r) ≤ max (height l) (height r) + 1 := by
  induction l, r using merge.induct with
  | case1 r => simp [merge, height]
  | case2 l => simp [merge, height]
  | case3 l₁ a₁ r₁ l₂ a₂ r₂ hle ih =>
      simp only [merge, hle, ite_true]
      simp only [height]
      have h1 := ih
      omega
  | case4 l₁ a₁ r₁ l₂ a₂ r₂ hle ih =>
      simp only [merge, hle, ite_false]
      simp only [height]
      have h1 := ih
      omega

omit [DecidableLT α] [DecidableEq α] in
/-- Corollary: `height (merge l r) ≤ height (Node l x r)` for every root `x`:
    the merge is no taller than the node built from its arguments. -/
theorem merge_height_display (l r : Tree α) (x : α) :
    height (merge l r) ≤ height (Tree.Node l x r) := by
  have h := merge_height l r
  have hH : height (Tree.Node l x r) = max (height l) (height r) + 1 := rfl
  rw [hH]
  exact h

/-- Step count of `merge`. -/
def tMerge : Tree α → Tree α → ℕ
  | .Leaf, _ => 0
  | _, .Leaf => 0
  | .Node l₁ a₁ r₁, .Node l₂ a₂ r₂ =>
      if a₁ ≤ a₂ then 1 + tMerge l₁ r₁ else 1 + tMerge l₂ r₂
termination_by l r => size l + size r
decreasing_by all_goals simp only [size]; omega

/-- Step count of extraction by merging, well-founded on `size t`. -/
def tListOfA : Tree α → ℕ
  | .Leaf => 0
  | .Node l a r => 1 + tMerge l r + tListOfA (merge l r)
termination_by t => size t
decreasing_by simp only [merge_size, size]; omega

omit [DecidableLT α] [DecidableEq α] in
/-- The step count of merging is at most the maximum height. -/
theorem tMerge_height (l r : Tree α) :
    tMerge l r ≤ max (height l) (height r) := by
  induction l, r using tMerge.induct with
  | case1 r => simp [tMerge]
  | case2 l => simp [tMerge]
  | case3 l₁ a₁ r₁ l₂ a₂ r₂ hle ih =>
      simp only [tMerge, hle, ite_true]
      have h1 := ih
      simp only [height] at *
      omega
  | case4 l₁ a₁ r₁ l₂ a₂ r₂ hle ih =>
      simp only [tMerge, hle, ite_false]
      have h1 := ih
      simp only [height] at *
      omega

omit [DecidableLT α] [DecidableEq α] in
/-- Step-count bound for extraction by merging, proved by strong
    induction on `size t`: if `height t ≤ n` then `tListOfA t ≤ 2 * n * size t`,
    for every `t`, with no `braun` / `Heap` hypothesis. It is the bound
    itself, not an induction principle; `tListOfA_bound` instantiates it
    at `n = height t`. -/
theorem tListOfA_induct : ∀ (t : Tree α) (n : ℕ),
    height t ≤ n → tListOfA t ≤ 2 * n * size t := by
  intro t
  induction h : size t using Nat.strong_induction_on generalizing t with
  | _ m ih =>
      cases t with
      | Leaf => simp [tListOfA]
      | Node l a r =>
          intro n hn
          have ht : tListOfA (Tree.Node l a r) = 1 + tMerge l r + tListOfA (merge l r) := by
            simp [tListOfA]
          have hmh : height (merge l r) ≤ height (Tree.Node l a r) := by
            have h1 := merge_height l r
            simp only [height] at h1 ⊢
            omega
          have hlt : size (merge l r) < m := by
            have : size (Tree.Node l a r) = m := h
            have hms := merge_size l r
            simp only [size] at this ⊢
            omega
          have hih := ih (size (merge l r)) hlt (merge l r) rfl n (le_trans hmh hn)
          have htm := tMerge_height l r
          simp only [height] at hn
          have hexp : 2 * n * m = 2 * n * size (merge l r) + 2 * n := by
            have hms := merge_size l r
            have hsz2 : size (Tree.Node l a r) = size l + size r + 1 := rfl
            have hm : m = size (merge l r) + 1 := by omega
            rw [hm]
            ring
          rw [ht, hexp]
          omega

omit [DecidableLT α] [DecidableEq α] in
/-- Step-count bound for extraction by merging: `tListOfA t ≤ 2 * height t * size t`, for every
    `t`. -/
theorem tListOfA_bound (t : Tree α) :
    tListOfA t ≤ 2 * height t * size t :=
  tListOfA_induct t (height t) le_rfl

omit [DecidableLT α] [DecidableEq α] in
/-- Logarithmic step-count bound for extraction by merging on `braun`
    trees: `tListOfA t ≤ 2 * Nat.clog 2 (size t + 1) * size t` when
    `braun t`, via `height_acomplete`. -/
theorem tListOfA_log_bound (t : Tree α) (hb : braun t) :
    tListOfA t ≤ 2 * Nat.clog 2 (size t + 1) * size t := by
  have hbound := tListOfA_bound t
  have hheight : height t = Nat.clog 2 (size t + 1) := by
    have hac : acomplete t := braun_acomplete hb
    have h := height_acomplete hac
    exact h
  rw [hheight] at hbound
  exact hbound

omit [DecidableEq α] in
/-- Step-count bound for Algorithm A: `T_heapOfA xs + tListOfA (heapOfA xs) ≤ 3 * xs.length *
    (Nat.clog 2 (xs.length + 1) + 1)`. -/
theorem t_sortA (xs : List α) :
    T_heapOfA xs + tListOfA (heapOfA xs) ≤
      3 * xs.length * (Nat.clog 2 (xs.length + 1) + 1) := by
  have h1 := T_heapOfA_log_bound xs
  have h2 := tListOfA_log_bound (heapOfA xs) (braun_heapOfA xs)
  rw [size_heapOfA] at h2
  -- `3 * L * (N + 1) = (L * (N + 1) + 2 * N * L) + 2 * L`: the
  -- two `A`-bounds leave `2 * L` of slack.
  have h3 : 3 * xs.length * (Nat.clog 2 (xs.length + 1) + 1) =
      (xs.length * (Nat.clog 2 (xs.length + 1) + 1) + 2 * Nat.clog 2 (xs.length + 1) * xs.length) +
        2 * xs.length := by
    ring
  rw [h3]
  exact Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_add_right _ _)



/-! ### Phase 2, Algorithm B: `listOfB` and `heapOfB` -/

/-- Extract by repeated deletion, defined by fuel. It terminates on
    Braun trees, since `delMin` removes one element; the fuel `size t` is
    the termination certificate, and `listOfB'_node` is the unfolding
    equation on Braun trees. -/
def listOfB : ℕ → Tree α → List α
  | _, .Leaf => []
  | 0, .Node _ _ _ => []
  | (n + 1), .Node l a r => a :: listOfB n (delMin (Tree.Node l a r))

/-- `listOfB'` of a tree, with fuel `size t`. -/
def listOfB' (t : Tree α) : List α := listOfB (size t) t

omit [DecidableLT α] [DecidableEq α] in
/-- Unfolding equation for `listOfB'` on a Braun node. -/
theorem listOfB'_node {l : Tree α} {a : α} {r : Tree α}
    (hb : braun (Tree.Node l a r)) :
    listOfB' (Tree.Node l a r) = a :: listOfB' (delMin (Tree.Node l a r)) := by
  change listOfB (size (Tree.Node l a r)) (Tree.Node l a r) =
    a :: listOfB (size (delMin (Tree.Node l a r))) (delMin (Tree.Node l a r))
  have hsz : size (delMin (Tree.Node l a r)) = size (Tree.Node l a r) - 1 :=
    size_delMin hb
  have hfuel : size (Tree.Node l a r) =
      size (delMin (Tree.Node l a r)) + 1 := by
    have hpos : 0 < size (Tree.Node l a r) := by simp [size]
    omega
  rw [hfuel]
  simp only [listOfB]

omit [DecidableLT α] [DecidableEq α] in
/-- Extraction by repeated deletion preserves the multiset, when `braun t`, by strong induction
    on `size t`. -/
theorem mset_listOfB : ∀ (t : Tree α), braun t →
    ((listOfB' t : List α) : Multiset α) = msetTree t := by
  intro t
  induction h : size t using Nat.strong_induction_on generalizing t with
  | _ m ih =>
      cases t with
      | Leaf => intro _; simp [listOfB', listOfB, msetTree]
      | Node l a r =>
          intro hb
          rw [listOfB'_node hb]
          have hlt : size (delMin (Tree.Node l a r)) < m := by
            have hsz := size_delMin (t := Tree.Node l a r) hb
            have : size (Tree.Node l a r) = m := h
            have hpos : 0 < size (Tree.Node l a r) := by simp [size]
            omega
          have h1 := ih (size (delMin (Tree.Node l a r))) hlt
            (delMin (Tree.Node l a r)) rfl (braun_delMin hb)
          have hdelm : msetTree (delMin (Tree.Node l a r)) =
              msetTree (Tree.Node l a r) - {a} :=
            mset_delMin hb (by simp) l a r rfl
          have hcoe : ((a :: listOfB' (delMin (Tree.Node l a r)) : List α) : Multiset α) =
              {a} + ((listOfB' (delMin (Tree.Node l a r)) : List α) : Multiset α) := by simp
          have hle : ({a} : Multiset α) ≤ msetTree (Tree.Node l a r) :=
            Multiset.singleton_le.mpr (by simp [msetTree])
          rw [hcoe, h1, hdelm, add_tsub_cancel_of_le hle]

omit [DecidableLT α] [DecidableEq α] in
/-- Extraction by repeated deletion, at the level of element sets:
    `y ∈ listOfB' t ↔ y ∈ setTree t` when `braun t`. -/
theorem set_listOfB : ∀ (t : Tree α), braun t →
    ∀ (y : α), y ∈ listOfB' t ↔ y ∈ setTree t := by
  intro t
  induction h : size t using Nat.strong_induction_on generalizing t with
  | _ m ih =>
      cases t with
      | Leaf => intro _ y; simp [listOfB', listOfB, setTree]
      | Node l a r =>
          intro hb y
          rw [listOfB'_node hb]
          simp only [List.mem_cons]
          constructor
          · rintro (rfl | hy)
            · simp [setTree]
            · have hlt : size (delMin (Tree.Node l a r)) < m := by
                have hsz := size_delMin (t := Tree.Node l a r) hb
                have : size (Tree.Node l a r) = m := h
                have hpos : 0 < size (Tree.Node l a r) := by simp [size]
                omega
              have h1 := ih (size (delMin (Tree.Node l a r))) hlt
                (delMin (Tree.Node l a r)) rfl (braun_delMin hb) y
              have hy' : y ∈ setTree (delMin (Tree.Node l a r)) := h1.mp hy
              have hy_mset : y ∈ msetTree (delMin (Tree.Node l a r)) :=
                mem_setTree.mp hy'
              have hy_le : y ∈ msetTree (Tree.Node l a r) := by
                have hdelm : msetTree (delMin (Tree.Node l a r)) =
                    msetTree (Tree.Node l a r) - {a} :=
                  mset_delMin hb (by simp) l a r rfl
                rw [hdelm] at hy_mset
                exact Multiset.mem_of_le (Multiset.sub_le_self _ _) hy_mset
              exact mem_setTree.mpr hy_le
          · intro hy
            by_cases hya : y = a
            · exact Or.inl hya
            · right
              have hlt : size (delMin (Tree.Node l a r)) < m := by
                have hsz := size_delMin (t := Tree.Node l a r) hb
                have : size (Tree.Node l a r) = m := h
                have hpos : 0 < size (Tree.Node l a r) := by simp [size]
                omega
              have h1 := ih (size (delMin (Tree.Node l a r))) hlt
                (delMin (Tree.Node l a r)) rfl (braun_delMin hb) y
              apply h1.mpr
              have hy_mset : y ∈ msetTree (Tree.Node l a r) :=
                mem_setTree.mp hy
              have hdelm : msetTree (delMin (Tree.Node l a r)) =
                  msetTree (Tree.Node l a r) - {a} :=
                mset_delMin hb (by simp) l a r rfl
              rw [mem_setTree, hdelm]
              have hcount : (msetTree (Tree.Node l a r) - {a}).count y =
                  (msetTree (Tree.Node l a r)).count y := by
                rw [Multiset.count_sub, Multiset.count_singleton]
                simp [hya]
              rw [← Multiset.count_pos, hcount]
              exact Multiset.count_pos.mpr hy_mset

omit [DecidableLT α] [DecidableEq α] in
/-- Extraction by repeated deletion produces a sorted list:
    `List.Pairwise (· ≤ ·) (listOfB' t)` when `braun t` and `Heap t`,
    by strong induction on `size t`. -/
theorem sorted_listOfB : ∀ (t : Tree α), braun t → Heap t →
    List.Pairwise (· ≤ ·) (listOfB' t) := by
  intro t
  induction h : size t using Nat.strong_induction_on generalizing t with
  | _ m ih =>
      cases t with
      | Leaf => intro _ _; simp [listOfB', listOfB]
      | Node l a r =>
          intro hb ht
          rw [listOfB'_node hb]
          have htNode : Heap (Tree.Node l a r) := ht
          have hlt : size (delMin (Tree.Node l a r)) < m := by
            have hsz := size_delMin (t := Tree.Node l a r) hb
            have : size (Tree.Node l a r) = m := h
            have hpos : 0 < size (Tree.Node l a r) := by simp [size]
            omega
          have h1 := ih (size (delMin (Tree.Node l a r))) hlt
            (delMin (Tree.Node l a r)) rfl (braun_delMin hb) (heap_delMin ht hb)
          refine List.pairwise_cons.mpr ⟨?_, h1⟩
          intro b hb_mem
          have hb' : b ∈ setTree (delMin (Tree.Node l a r)) := by
            have hs := set_listOfB (delMin (Tree.Node l a r)) (braun_delMin hb) b
            exact hs.mp hb_mem
          have hb_mset : b ∈ msetTree (delMin (Tree.Node l a r)) :=
            mem_setTree.mp hb'
          have hb_le : b ∈ msetTree (Tree.Node l a r) := by
            have hdelm : msetTree (delMin (Tree.Node l a r)) =
                msetTree (Tree.Node l a r) - {a} :=
              mset_delMin hb (by simp) l a r rfl
            rw [hdelm] at hb_mset
            exact Multiset.mem_of_le (Multiset.sub_le_self _ _) hb_mset
          exact heap_root_le htNode b hb_le

/-- the `heapify` heap of a list. -/
def heapOfB (xs : List α) : Tree α := (heapify xs.length xs).1

omit [DecidableLT α] [DecidableEq α] in
/-- The list produced by Algorithm B is sorted. -/
theorem sortedB (xs : List α) : List.Pairwise (· ≤ ·) (listOfB' (heapOfB xs)) :=
  sorted_listOfB (heapOfB xs) (braun_heapify (le_refl _)) (heap_heapify (le_refl _))

omit [DecidableLT α] [DecidableEq α] in
/-- Algorithm B preserves the multiset. -/
theorem msetB (xs : List α) :
    ((listOfB' (heapOfB xs) : List α) : Multiset α) = (xs : Multiset α) := by
  rw [mset_listOfB (heapOfB xs) (braun_heapify (le_refl _))]
  rw [heapOfB, mset_heapify (le_refl _)]
  simp

/-- Time of building a heap by `heapify`: `length xs + tHeapify (length xs) xs`. -/
def T_heapOfB (xs : List α) : ℕ := xs.length + tHeapify xs.length xs

omit [DecidableLT α] [DecidableEq α] in
/-- The `heapify` heap
    has `length xs` elements. -/
theorem size_heapOfB (xs : List α) : size (heapOfB xs) = xs.length := by
  rw [heapOfB, size_eq_card_msetTree, mset_heapify (le_refl _), List.take_length]
  simp

/-! ### Phase 2, Algorithm B: running time -/

/-- Step count of deleting the leftmost element. -/
def tDelLeft : Tree α → ℕ
  | .Leaf => 0
  | .Node .Leaf _ _ => 1
  | .Node (.Node l₁ x₁ r₁) _x _r =>
      match delLeft (Tree.Node l₁ x₁ r₁) with
      | some (_, _) => 2 + tDelLeft (Tree.Node l₁ x₁ r₁)
      | none => 2 + tDelLeft (Tree.Node l₁ x₁ r₁)

/-- Step count of deleting the minimum. -/
def tDelMin : Tree α → ℕ
  | .Leaf => 0
  | .Node .Leaf _ _ => 0
  | .Node (.Node l₁ x₁ r₁) _ r =>
      match delLeft (Tree.Node l₁ x₁ r₁) with
      | some (y, l') => tDelLeft (Tree.Node l₁ x₁ r₁) + tSiftDown r y l'
      | none => tDelLeft (Tree.Node l₁ x₁ r₁)

/-- Step count of extraction by repeated deletion, defined by fuel
    (it terminates on Braun trees; the fuel `size t` is the certificate). -/
def tListOfB : ℕ → Tree α → ℕ
  | _, .Leaf => 0
  | 0, .Node _ _ _ => 0
  | (n + 1), .Node l a r =>
      1 + tDelMin (Tree.Node l a r) + tListOfB n (delMin (Tree.Node l a r))

/-- `tListOfB'` of a tree, with fuel `size t`. -/
def tListOfB' (t : Tree α) : ℕ := tListOfB (size t) t

omit [DecidableLT α] [DecidableEq α] in
/-- Unfolding equation for `tListOfB'` on a Braun node. -/
theorem tListOfB'_node {l : Tree α} {a : α} {r : Tree α}
    (hb : braun (Tree.Node l a r)) :
    tListOfB' (Tree.Node l a r) =
      1 + tDelMin (Tree.Node l a r) + tListOfB' (delMin (Tree.Node l a r)) := by
  change tListOfB (size (Tree.Node l a r)) (Tree.Node l a r) =
    1 + tDelMin (Tree.Node l a r)
      + tListOfB (size (delMin (Tree.Node l a r)))
        (delMin (Tree.Node l a r))
  have hsz : size (delMin (Tree.Node l a r)) = size (Tree.Node l a r) - 1 :=
    size_delMin hb
  have hfuel : size (Tree.Node l a r) =
      size (delMin (Tree.Node l a r)) + 1 := by
    have hpos : 0 < size (Tree.Node l a r) := by simp [size]
    omega
  rw [hfuel]
  simp only [tListOfB]

omit [LinearOrder α] [DecidableLT α] [DecidableLE α] [DecidableEq α] in
/-- Step-count bound for `tDelLeft`: `tDelLeft t ≤ 2 * height t` for non-empty `t`, with no
    `braun` / `Heap` hypothesis. -/
theorem tDelLeft_bound {t : Tree α} (ht : t ≠ Tree.Leaf) :
    tDelLeft t ≤ 2 * height t := by
  induction t with
  | Leaf => exact absurd rfl ht
  | Node l c r ih =>
      cases l with
      | Leaf =>
          simp only [tDelLeft, height]
          omega
      | Node l₁ x₁ r₁ =>
          have h1 : tDelLeft (Tree.Node l₁ x₁ r₁) ≤ 2 * height (Tree.Node l₁ x₁ r₁) :=
            ih (by simp)
          cases hdl : delLeft (Tree.Node l₁ x₁ r₁) with
          | none =>
              obtain ⟨y, l', hdl'⟩ := delLeft_some_of_ne_leaf
                (show (Tree.Node l₁ x₁ r₁ : Tree α) ≠ Tree.Leaf by simp)
              rw [hdl'] at hdl; contradiction
          | some p =>
              have hT : tDelLeft (Tree.Node (Tree.Node l₁ x₁ r₁) c r) =
                  2 + tDelLeft (Tree.Node l₁ x₁ r₁) := by simp [tDelLeft, hdl]
              have hd : height (Tree.Node (Tree.Node l₁ x₁ r₁) c r) =
                  max (height (Tree.Node l₁ x₁ r₁)) (height r) + 1 := rfl
              rw [hT]
              omega

omit [LinearOrder α] [DecidableLT α] [DecidableLE α] [DecidableEq α] in
/-- Height bound for the tree left after deleting the leftmost element: `height t' ≤ height t`
    when `delLeft t = some (y, t')`; the `t ≠ Leaf` hypothesis is redundant (implied by `some`)
    but kept for the induction. -/
theorem delLeft_height {t : Tree α} {y : α} {t' : Tree α}
    (h : delLeft t = some (y, t')) (ht : t ≠ Tree.Leaf) :
    height t' ≤ height t := by
  induction t generalizing y t' with
  | Leaf =>
      simp only [delLeft] at h
      cases h
  | Node l c r ih =>
      cases l with
      | Leaf =>
          simp only [delLeft] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [height]
          omega
      | Node l₁ x₁ r₁ =>
          cases hdl : delLeft (Tree.Node l₁ x₁ r₁) with
          | none =>
              obtain ⟨z, l'', hdl'⟩ := delLeft_some_of_ne_leaf
                (show (Tree.Node l₁ x₁ r₁ : Tree α) ≠ Tree.Leaf by simp)
              rw [hdl'] at hdl; contradiction
          | some q =>
              obtain ⟨z, l''⟩ := q
              have h1 : delLeft (Tree.Node l₁ x₁ r₁) = some (z, l'') := hdl
              have h2 := ih h1 (by simp)
              simp only [delLeft, hdl] at h
              obtain ⟨rfl, rfl⟩ := h
              have hmax : max (height r) (height l'') ≤
                  max (height (Tree.Node l₁ x₁ r₁)) (height r) := by
                simp only [max_def]
                split_ifs
                all_goals omega
              exact Nat.add_le_add_right hmax 1

omit [DecidableLT α] [DecidableEq α] in
/-- Step-count bound for `tDelMin`: `tDelMin t ≤ 3 * height t` when `braun t`. -/
theorem tDelMin_bound {t : Tree α} (hb : braun t) :
    tDelMin t ≤ 3 * height t := by
  cases t with
  | Leaf => simp [tDelMin, height]
  | Node l c r =>
      cases l with
      | Leaf => simp [tDelMin, height]
      | Node l₁ x₁ r₁ =>
          cases hdl : delLeft (Tree.Node l₁ x₁ r₁) with
          | none =>
              obtain ⟨y, l', hdl'⟩ := delLeft_some_of_ne_leaf
                (show (Tree.Node l₁ x₁ r₁ : Tree α) ≠ Tree.Leaf by simp)
              rw [hdl'] at hdl; contradiction
          | some p =>
              obtain ⟨y, l'⟩ := p
              have hdl' : delLeft (Tree.Node l₁ x₁ r₁) = some (y, l') := hdl
              have hbl : braun (Tree.Node l₁ x₁ r₁) := by
                rw [braun_node] at hb
                exact hb.2.1
              have hbr : braun (Tree.Node r y l') := by
                exact braun_siftDown_arg hb hdl'
              have h1 : tDelLeft (Tree.Node l₁ x₁ r₁) ≤
                  2 * height (Tree.Node l₁ x₁ r₁) :=
                tDelLeft_bound (by simp)
              have h2 : tSiftDown r y l' ≤ height (Tree.Node r y l') :=
                tSiftDown_height hbr
              have h3 : height (Tree.Node r y l') ≤
                  height (Tree.Node (Tree.Node l₁ x₁ r₁) c r) := by
                have hh1 := delLeft_height hdl' (by simp)
                simp only [height] at *
                omega
              have ha : height (Tree.Node l₁ x₁ r₁) ≤
                  height (Tree.Node (Tree.Node l₁ x₁ r₁) c r) := by
                simp only [height]
                omega
              have hT : tDelMin (Tree.Node (Tree.Node l₁ x₁ r₁) c r) =
                  tDelLeft (Tree.Node l₁ x₁ r₁) + tSiftDown r y l' := by
                simp [tDelMin, hdl]
              rw [hT]
              omega

omit [DecidableLT α] [DecidableEq α] in
/-- Deleting the minimum does not increase the height: `height (delMin t) ≤ height t` when
    `braun t`. -/
theorem delMin_height {t : Tree α} (hb : braun t) :
    height (delMin t) ≤ height t := by
  cases t with
  | Leaf => simp [delMin, height]
  | Node l c r =>
      cases l with
      | Leaf => simp [delMin, height]
      | Node l₁ x₁ r₁ =>
          cases hdl : delLeft (Tree.Node l₁ x₁ r₁) with
          | none =>
              obtain ⟨y, l', hdl'⟩ := delLeft_some_of_ne_leaf
                (show (Tree.Node l₁ x₁ r₁ : Tree α) ≠ Tree.Leaf by simp)
              rw [hdl'] at hdl; contradiction
          | some p =>
              obtain ⟨y, l'⟩ := p
              have hdl' : delLeft (Tree.Node l₁ x₁ r₁) = some (y, l') := hdl
              have hbr : braun (Tree.Node r y l') := braun_siftDown_arg hb hdl'
              have h1 : height (siftDown r y l') ≤ height (Tree.Node r y l') :=
                siftDown_height hbr
              have h2 : height (Tree.Node r y l') ≤
                  height (Tree.Node (Tree.Node l₁ x₁ r₁) c r) := by
                have hh1 := delLeft_height hdl' (by simp)
                simp only [height] at *
                omega
              have hsd : delMin (Tree.Node (Tree.Node l₁ x₁ r₁) c r)
                  = siftDown r y l' := by
                simp [delMin, hdl]
              rw [hsd]
              omega

omit [DecidableLT α] [DecidableEq α] in
/-- Step-count bound for extraction by repeated deletion, proved by
    strong induction on `size t`: if `braun t` and `height t ≤ n` then
    `tListOfB' t ≤ 3 * (n + 1) * size t`. It is the bound itself, not an
    induction principle; `tListOfB_bound` instantiates it at
    `n = height t`. -/
theorem tListOfB_induct : ∀ (t : Tree α) (n : ℕ),
    braun t → height t ≤ n → tListOfB' t ≤ 3 * (n + 1) * size t := by
  intro t
  induction h : size t using Nat.strong_induction_on generalizing t with
  | _ m ih =>
      cases t with
      | Leaf => intro _ n _; simp [tListOfB', tListOfB, size]
      | Node l a r =>
          intro n hb hn
          rw [tListOfB'_node hb]
          have hlt : size (delMin (Tree.Node l a r)) < m := by
            have hsz := size_delMin (t := Tree.Node l a r) hb
            have : size (Tree.Node l a r) = m := h
            have hpos : 0 < size (Tree.Node l a r) := by simp [size]
            omega
          have hih := ih (size (delMin (Tree.Node l a r))) hlt
            (delMin (Tree.Node l a r)) rfl n (braun_delMin hb) (le_trans (delMin_height hb) hn)
          have htm := tDelMin_bound hb
          have hsz : size (Tree.Node l a r) = size (delMin (Tree.Node l a r)) + 1 := by
            have h1 := size_delMin (t := Tree.Node l a r) hb
            have hpos : 0 < size (Tree.Node l a r) := by simp [size]
            omega
          have hexp : 3 * (n + 1) * m =
              3 * (n + 1) * size (delMin (Tree.Node l a r)) + 3 * (n + 1) := by
            have : m = size (delMin (Tree.Node l a r)) + 1 := by omega
            rw [this]
            ring
          have hgoal : 1 + tDelMin (Tree.Node l a r)
              + tListOfB' (delMin (Tree.Node l a r)) ≤ 3 * (n + 1) * m := by
            have hn' : height (Tree.Node l a r) ≤ n := hn
            omega
          exact hgoal

omit [DecidableLT α] [DecidableEq α] in
/-- Step-count bound for extraction by repeated deletion: `tListOfB' t ≤ 3 * (height t + 1) *
    size t` when `braun t`. -/
theorem tListOfB_bound (t : Tree α) (hb : braun t) :
    tListOfB' t ≤ 3 * (height t + 1) * size t :=
  tListOfB_induct t (height t) hb le_rfl

omit [DecidableLT α] [DecidableEq α] in
/-- Logarithmic step-count bound for extraction by repeated deletion on
    `braun` trees: `tListOfB' t ≤ 3 * (Nat.clog 2 (size t + 1) + 1) * size t`
    when `braun t`, via `height_acomplete`. -/
theorem tListOfB_log_bound (t : Tree α) (hb : braun t) :
    tListOfB' t ≤ 3 * (Nat.clog 2 (size t + 1) + 1) * size t := by
  have hbound := tListOfB_bound t hb
  have hheight : height t = Nat.clog 2 (size t + 1) := by
    have hac : acomplete t := braun_acomplete hb
    have h := height_acomplete hac
    exact h
  rw [hheight] at hbound
  exact hbound

omit [DecidableLT α] [DecidableEq α] in
/-- Step-count bound for building the `heapify` heap: `T_heapOfB xs ≤ 6 * xs.length + 1`. -/
theorem tHeapOfB_bound (xs : List α) :
    T_heapOfB xs ≤ 6 * xs.length + 1 := by
  change xs.length + tHeapify xs.length xs ≤ 6 * xs.length + 1
  have h := t_heapify_bound (le_refl xs.length)
  omega

omit [DecidableLT α] [DecidableEq α] in
/-- Step-count bound for Algorithm B: `T_heapOfB xs + tListOfB' (heapOfB xs) ≤ 3 * xs.length *
    (Nat.clog 2 (xs.length + 1) + 3) + 1`. -/
theorem t_sortB (xs : List α) :
    T_heapOfB xs + tListOfB' (heapOfB xs) ≤
      3 * xs.length * (Nat.clog 2 (xs.length + 1) + 3) + 1 := by
  have h1 : T_heapOfB xs ≤ 6 * xs.length + 1 := tHeapOfB_bound xs
  have h2 := tListOfB_log_bound (heapOfB xs) (braun_heapify (le_refl _))
  rw [size_heapOfB] at h2
  have h3 : 3 * xs.length * (Nat.clog 2 (xs.length + 1) + 3) + 1 =
      (6 * xs.length + 1) + 3 * (Nat.clog 2 (xs.length + 1) + 1) * xs.length := by
    ring
  rw [h3]
  exact Nat.add_le_add h1 h2

end Cslib.Algorithms.Lean.BraunTree.Sorting
