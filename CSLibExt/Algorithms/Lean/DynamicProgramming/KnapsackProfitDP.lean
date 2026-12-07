/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.Knapsack
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Find

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Profit-indexed dynamic programming for zero-one knapsack

This module verifies an exact profit-indexed dynamic program for zero-one knapsack. The items are
the `Item`s of the verified capacity-indexed program in
`CSLibExt.Algorithms.Lean.DynamicProgramming.Knapsack`, with the same `Feasible`, `totalWeight`
and `totalValue`, and the prefix lemmas of that module. Item $k$ has a profit $p_k$, given as the
$k$-th entry of an array: the values for exact knapsack, or any other profits. With rounded
values as profits it is the exact step of the knapsack FPTAS of Williamson and Shmoys
(Algorithm 3.2).

## The recurrence

For $0 \le k \le n$ and $p \in \mathbb{N}$, `minWeight pr items k p` is the least total weight of
a set of indices below $k$ whose total profit is exactly $p$, and `none` if no such set exists
(`minWeight_sound`, `minWeight_complete`): $A(0, 0) = 0$, $A(0, p) = \bot$ for $p > 0$, and
$A(k + 1, p) = \min(A(k, p), A(k, p - p_k) + w_k)$, where the second option is present only when
$p_k \le p$ and $A(k, p - p_k)$ is reachable. Each new row reads only the previous row, so each
item is used at most once, also with zero profit or zero weight. `walk` walks back from row $n$:
when $A(k + 1, p) = A(k, p)$ it skips item $k$, otherwise it selects index $k$ and continues at
$p - p_k$; `walk_correct` proves that it returns a set of original indices with exactly the
requested profit and weight, together with its true value. The answer is the largest profit
$p^\ast \le P$ whose minimum weight is at most $W$ (`optProfit`, a `Nat.findGreatest`).

## The word-RAM implementation

`solveCore` runs on a unit-cost word RAM. Its instructions are written out in the code, one tick
each:
* `rd a i d` reads the word at index $i$ of an array;
* `wr a x` writes the next word of an array being filled from left to right (table rows, the
  profit array and the witness vector are filled this way);
* `st a i x` overwrites the word at index $i$ of an array;
* `op x` is one arithmetic or comparison instruction with result $x$: an addition, a truncated
  subtraction, a multiplication, a division, a comparison ($\le$ or $=$) together with the
  conditional jump on its outcome, a minimum, or a selection between two words;
* `op2 x` is two such instructions: a sentinel test followed by an addition, a comparison
  followed by a selection, or a sentinel test followed by a comparison;
* `TimeM.tick 1` is one loop-control instruction (counter update, bound test and jump), and in
  `emit` the instruction that links a new output cell.
Reading a field of the current input-list node in `loadItems` counts as a read. A `pure` only
returns words already held in registers. A table cell is a word holding a weight or a sentinel for
`none`; the sentinel is the largest word, so the minimum of two cells is one instruction.
Memory is a fixed set of separately indexed arrays: the weight, profit and value arrays, the
table (an array of $n + 1$ rows, each an array of $P + 1$ cells), the witness vector and the
output list. An address is an array together with an index into it; no flat address space is
assumed.

`solve` first loads the item list into the weight and value arrays in one pass (`loadItems`), so
every later access is an array access. `solveCore` computes $P = \sum_k p_k$, fills the
$(n + 1) \times (P + 1)$ table row by row, scans the last row for the largest profit
$p^\ast \le P$ whose minimum weight is at most the capacity $W$, reconstructs the witness as an
$n$-bit characteristic vector by overwriting distinct positions while adding up its true value
(`recon`), and emits the selected indices as a list by one more scan of the vector (`emit`); the
output is that list, whose denotation is the returned index set, together with the value.

`solveCore_correct` proves the output feasible, its reported value equal to the true value of the
returned set, and its total profit maximal among all feasible sets; `solve_correct` specializes it
to exact knapsack, and `solve_value_eq_knapsack_solve` checks it against the capacity-indexed
`Knapsack.solve`. `solveCore_time_le` bounds the number of instructions by
$14 (n + 1)(P + 1) + 23 n + 6$ and `solve_time_le` adds $5n$ for loading the list; these bounds
do not depend on $W$, although the actual counts can. `solveCore_run_bounds` proves that the run
is `RunWithin` the bound `wordBound` $= (n + 1)(P + 1) + \sum_i w_i + \sum_i v_i + W$: every
index into an array, the profit sums, the item data read, every cell of the computed table and
every candidate formed from it, every intermediate result of the scan, the profit index and
running value at every row of the reconstruction (`reconFrom`, `recon_split`), and the reported
value are at most `wordBound`. So words of $\lceil \log_2 (\mathrm{wordBound} + 1) \rceil$ bits
suffice for this memory model. Counting all words of all arrays together can exceed
`wordBound`, so the bound does not cover a flat address space.

## References

* D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
  University Press, 2011, Section 3.1. Algorithm 3.1 keeps the nondominated (weight, profit)
  pairs; this module uses the dense profit-indexed table, which stores for every profit the
  least weight of a pair with that profit.
* S. Dasgupta, C. H. Papadimitriou and U. V. Vazirani, *Algorithms*, McGraw-Hill, 2006,
  Section 6.4 (zero-one knapsack).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.TimeM.Knapsack.ProfitDP

/-! ### The recurrence and its correctness -/

/-- **Weight of the item at a position.** The weight of item $k$, and $0$ past the end. -/
def itemWeight (items : List Item) (k : Nat) : Nat := (items.getD k ⟨0, 0⟩).weight

/-- **Value of the item at a position.** The value of item $k$, and $0$ past the end. -/
def itemValue (items : List Item) (k : Nat) : Nat := (items.getD k ⟨0, 0⟩).value

/-- **Total profit of a knapsack selection.** For profits $p_0, p_1, \dots$ indexed by position
and a set $S$ of item indices, the total profit of $S$ is $\sum_{i \in S} p_i$. -/
def totalProfit (pr : Nat → Nat) (items : List Item) (chosen : Finset (Fin items.length)) :
    Nat :=
  chosen.sum fun i => pr i.val

/-- **Profit sum.** $P = \sum_{k < n} p_k$. -/
def profitTotal (pr : Nat → Nat) (n : Nat) : Nat := ∑ k ∈ Finset.range n, pr k

/-- **Profit-indexed knapsack transition.** For an item with profit $p_k$ and weight $w_k$ and the
previous row $A$, the new entry at profit $p$ is the minimum of $A(p)$ (skip the item) and, when
$p_k \le p$, $A(p - p_k) + w_k$ (take it). `none` marks an unreachable profit, so the minimum is
`Option.merge min`, for which `none` is neutral. -/
def relax (pk wk : Nat) (up : Nat → Option Nat) (p : Nat) : Option Nat :=
  Option.merge min (up p) (if pk ≤ p then (up (p - pk)).map (· + wk) else none)

/-- **Minimum weight for an exact profit.** `minWeight pr items k p` follows the recurrence
$A(0, 0) = 0$, $A(0, p) = \bot$ for $p > 0$ and $A(k + 1, \cdot) =$ `relax` of item $k$
applied to $A(k, \cdot)$. For $k \le n$, by `minWeight_sound` and `minWeight_complete`, it is
the least total weight of a set of indices below $k$ with total profit exactly $p$, or `none` when
there is no such set. (For $k > n$ the recurrence reads past the end of the list, where the
items have weight $0$.) -/
def minWeight (pr : Nat → Nat) (items : List Item) : Nat → Nat → Option Nat
  | 0, p => if p = 0 then some 0 else none
  | k + 1, p => relax (pr k) (itemWeight items k) (minWeight pr items k) p

theorem itemWeight_eq (items : List Item) {k : Nat} (hk : k < items.length) :
    itemWeight items k = (items.get ⟨k, hk⟩).weight := by
  simp [itemWeight, List.getD_eq_getElem?_getD, hk]

theorem itemValue_eq (items : List Item) {k : Nat} (hk : k < items.length) :
    itemValue items k = (items.get ⟨k, hk⟩).value := by
  simp [itemValue, List.getD_eq_getElem?_getD, hk]

private theorem merge_min_eq_some {a b : Option Nat} {w : Nat}
    (h : Option.merge min a b = some w) : a = some w ∨ b = some w := by
  rcases Option.merge_eq_or_eq (f := min) (fun x y => min_choice x y) a b with h' | h'
  · exact Or.inl (h'.symm.trans h)
  · exact Or.inr (h'.symm.trans h)

private theorem merge_min_le_left {a b : Option Nat} {x : Nat} (h : a = some x) :
    ∃ w, Option.merge min a b = some w ∧ w ≤ x := by
  subst h
  cases b <;> simp

private theorem merge_min_le_right {a b : Option Nat} {y : Nat} (h : b = some y) :
    ∃ w, Option.merge min a b = some w ∧ w ≤ y := by
  subst h
  cases a <;> simp

private theorem merge_min_eq_right_of_ne {a b : Option Nat} (h : Option.merge min a b ≠ a) :
    Option.merge min a b = b :=
  (Option.merge_eq_or_eq (f := min) (fun x y => min_choice x y) a b).resolve_left h

private theorem totalProfit_insert (pr : Nat → Nat) (items : List Item)
    (chosen : Finset (Fin items.length)) (i : Fin items.length) (hi : i ∉ chosen) :
    totalProfit pr items (insert i chosen) = pr i.val + totalProfit pr items chosen := by
  simpa only [totalProfit] using
    Finset.sum_insert (s := chosen) (a := i) (f := fun j => pr j.val) hi

private theorem totalProfit_erase_add (pr : Nat → Nat) (items : List Item)
    (chosen : Finset (Fin items.length)) (i : Fin items.length) (hi : i ∈ chosen) :
    totalProfit pr items (chosen.erase i) + pr i.val = totalProfit pr items chosen := by
  simpa only [totalProfit] using Finset.sum_erase_add chosen (fun j => pr j.val) hi

/-- **Soundness of the minimum weights.** For $k \le n$, if `minWeight pr items k p = some w`,
then some set of indices below $k$ has total profit exactly $p$ and total weight exactly $w$. -/
theorem minWeight_sound (pr : Nat → Nat) (items : List Item) :
    ∀ k, k ≤ items.length → ∀ p w, minWeight pr items k p = some w →
      ∃ chosen : Finset (Fin items.length), Within chosen k ∧
        totalProfit pr items chosen = p ∧ totalWeight items chosen = w
  | 0, _, p, w, h => by
      simp only [minWeight] at h
      split at h
      · rename_i hp
        simp only [Option.some.injEq] at h
        subst hp h
        exact ⟨∅, by simp [Within], by simp [totalProfit], by simp [totalWeight]⟩
      · simp at h
  | k + 1, hk, p, w, h => by
      have ih := minWeight_sound pr items k (by omega)
      let idx : Fin items.length := ⟨k, by omega⟩
      have hitem : itemWeight items k = (items.get idx).weight := itemWeight_eq items _
      simp only [minWeight, relax, hitem] at h
      rcases merge_min_eq_some h with h1 | h2
      · obtain ⟨S, hS, hp, hw⟩ := ih p w h1
        exact ⟨S, within_mono hS (Nat.le_succ _), hp, hw⟩
      · split at h2
        · rename_i hle
          obtain ⟨w', hw', hww⟩ := Option.map_eq_some_iff.mp h2
          obtain ⟨S, hS, hp, hw⟩ := ih _ _ hw'
          have hnot : idx ∉ S := not_mem_of_within hS idx le_rfl
          refine ⟨insert idx S, within_insert hS idx rfl, ?_, ?_⟩
          · rw [totalProfit_insert _ _ _ _ hnot, hp]
            change pr k + (p - pr k) = p
            omega
          · rw [totalWeight_insert _ _ _ hnot, hw, ← hww]
            omega
        · simp at h2

/-- **Completeness of the minimum weights.** For $k \le n$ and every set $S$ of indices below
$k$, the entry of `minWeight pr items k` at the total profit of $S$ is a weight at most the total
weight of $S$. -/
theorem minWeight_complete (pr : Nat → Nat) (items : List Item) :
    ∀ k, k ≤ items.length → ∀ chosen : Finset (Fin items.length), Within chosen k →
      ∃ w, minWeight pr items k (totalProfit pr items chosen) = some w ∧
        w ≤ totalWeight items chosen
  | 0, _, S, hS => by
      rw [within_zero_eq_empty hS]
      exact ⟨0, by simp [minWeight, totalProfit], Nat.zero_le _⟩
  | k + 1, hk, S, hS => by
      have ih := minWeight_complete pr items k (by omega)
      let idx : Fin items.length := ⟨k, by omega⟩
      have hitem : itemWeight items k = (items.get idx).weight := itemWeight_eq items _
      simp only [minWeight, relax, hitem]
      by_cases hm : idx ∈ S
      · have hR : Within (S.erase idx) k :=
          within_of_succ_of_not_mem idx rfl (fun j hj => hS j (Finset.mem_of_mem_erase hj))
            (Finset.notMem_erase idx S)
        obtain ⟨w', h1, h2⟩ := ih _ hR
        have hp : totalProfit pr items (S.erase idx) + pr k = totalProfit pr items S :=
          totalProfit_erase_add pr items S idx hm
        have hw := totalWeight_erase_add items S idx hm
        rw [← hp]
        obtain ⟨w, hw1, hw2⟩ := merge_min_le_right
          (a := minWeight pr items k (totalProfit pr items (S.erase idx) + pr k))
          (b := if pr k ≤ totalProfit pr items (S.erase idx) + pr k then
            (minWeight pr items k (totalProfit pr items (S.erase idx) + pr k - pr k)).map
              (· + (items.get idx).weight)
            else none)
          (y := w' + (items.get idx).weight)
          (by simp [h1])
        exact ⟨w, hw1, by omega⟩
      · obtain ⟨w', h1, h2⟩ := ih S (within_of_succ_of_not_mem idx rfl hS hm)
        obtain ⟨w, hw1, hw2⟩ := merge_min_le_left (b := if pr k ≤ totalProfit pr items S then
            (minWeight pr items k (totalProfit pr items S - pr k)).map
              (· + (items.get idx).weight)
          else none) h1
        exact ⟨w, hw1, by omega⟩

/-- Every set of item indices uses only the first $n$ items. -/
theorem within_length {items : List Item} (chosen : Finset (Fin items.length)) :
    Within chosen items.length := fun j _ => j.isLt

/-- **Profits are bounded by the profit sum.** The total profit of every selection is at most
$P = \sum_{k < n} p_k$. -/
theorem totalProfit_le_profitTotal (pr : Nat → Nat) (items : List Item)
    (chosen : Finset (Fin items.length)) :
    totalProfit pr items chosen ≤ profitTotal pr items.length := by
  calc totalProfit pr items chosen
      ≤ ∑ i : Fin items.length, pr i.val :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ chosen)
    _ = profitTotal pr items.length := Fin.sum_univ_eq_sum_range pr items.length

/-- **Operand width of the table entries.** For $k \le n$, every reachable entry of
`minWeight pr items k` is at most the total weight of all items. -/
theorem minWeight_le_totalWeight (pr : Nat → Nat) (items : List Item) {k p w : Nat}
    (hk : k ≤ items.length) (h : minWeight pr items k p = some w) :
    w ≤ totalWeight items Finset.univ := by
  obtain ⟨S, -, -, hw⟩ := minWeight_sound pr items k hk p w h
  rw [← hw]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)

/-- **Reachable profits are at most the profit sum.** -/
theorem minWeight_eq_none_of_lt (pr : Nat → Nat) (items : List Item) {k p : Nat}
    (hk : k ≤ items.length) (hp : profitTotal pr items.length < p) :
    minWeight pr items k p = none := by
  cases h : minWeight pr items k p with
  | none => rfl
  | some w =>
      obtain ⟨S, -, hS, -⟩ := minWeight_sound pr items k hk p w h
      have := totalProfit_le_profitTotal pr items S
      omega

/-- **Walking back through the table.** From row $k + 1$ and profit $p$: if
$A(k + 1, p) = A(k, p)$ skip item $k$, otherwise select index $k$ and continue at profit
$p - p_k$. Returns the selected indices and the sum of their true values. -/
def walk (pr : Nat → Nat) (items : List Item) :
    Nat → Nat → Finset (Fin items.length) × Nat
  | 0, _ => (∅, 0)
  | k + 1, p =>
      if minWeight pr items (k + 1) p = minWeight pr items k p then walk pr items k p
      else if h : k < items.length then
        ((insert ⟨k, h⟩ (walk pr items k (p - pr k)).1),
          (walk pr items k (p - pr k)).2 + (items.get ⟨k, h⟩).value)
      else walk pr items k p

/-- **Correctness of the walk.** For $k \le n$ and `minWeight pr items k p = some w`, the walk
from row $k$ returns a set of indices below $k$ with total profit $p$ and total weight $w$,
together with its true total value. -/
theorem walk_correct (pr : Nat → Nat) (items : List Item) :
    ∀ k, k ≤ items.length → ∀ p w, minWeight pr items k p = some w →
      Within (walk pr items k p).1 k ∧ totalProfit pr items (walk pr items k p).1 = p ∧
        totalWeight items (walk pr items k p).1 = w ∧
        (walk pr items k p).2 = totalValue items (walk pr items k p).1
  | 0, _, p, w, h => by
      simp only [minWeight] at h
      split at h
      · rename_i hp0
        simp only [Option.some.injEq] at h
        subst hp0 h
        simp [walk, Within, totalProfit, totalWeight, totalValue]
      · simp at h
  | k + 1, hk, p, w, h => by
      have ih := walk_correct pr items k (by omega)
      simp only [walk]
      split
      · rename_i heq
        obtain ⟨h1, h2, h3, h4⟩ := ih p w (heq ▸ h)
        exact ⟨within_mono h1 (Nat.le_succ _), h2, h3, h4⟩
      · rename_i hne
        simp only [show k < items.length from by omega, ↓reduceDIte]
        let idx : Fin items.length := ⟨k, by omega⟩
        have hitem : itemWeight items k = (items.get idx).weight := itemWeight_eq items _
        change relax (pr k) (itemWeight items k) (minWeight pr items k) p ≠
          minWeight pr items k p at hne
        change relax (pr k) (itemWeight items k) (minWeight pr items k) p = some w at h
        rw [hitem] at hne h
        have hright := merge_min_eq_right_of_ne hne
        unfold relax at h
        rw [hright] at h
        split at h
        · rename_i hle
          obtain ⟨w', hw', hww⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨h1, h2, h3, h4⟩ := ih (p - pr k) w' hw'
          have hnot : idx ∉ (walk pr items k (p - pr k)).1 := not_mem_of_within h1 idx le_rfl
          refine ⟨within_insert h1 idx rfl, ?_, ?_, ?_⟩
          · change totalProfit pr items (insert idx _) = p
            rw [totalProfit_insert _ _ _ _ hnot, h2]
            change pr k + (p - pr k) = p
            omega
          · change totalWeight items (insert idx _) = w
            rw [totalWeight_insert _ _ _ hnot, h3, ← hww]
            omega
          · change _ + (items.get idx).value = totalValue items (insert idx _)
            rw [totalValue_insert _ _ _ hnot, h4]
            omega
        · simp at h

private theorem findGreatest_congr_le {P Q : Nat → Prop} [DecidablePred P] [DecidablePred Q]
    {p : Nat} (h : ∀ q ≤ p, P q ↔ Q q) : Nat.findGreatest P p = Nat.findGreatest Q p := by
  induction p with
  | zero => simp
  | succ p ih =>
      rw [Nat.findGreatest_succ, Nat.findGreatest_succ, ih fun q hq => h q (by omega)]
      by_cases hp : Q (p + 1)
      · simp [hp, (h (p + 1) le_rfl).mpr hp]
      · simp [hp, mt (h (p + 1) le_rfl).mp hp]

/-- **The optimal reachable profit.** The largest profit $p^\ast \le P$ whose minimum weight
over all $n$ items is at most $W$ (`Nat.findGreatest`, which gives $0$ when no positive profit
qualifies). -/
def optProfit (pr : Nat → Nat) (items : List Item) (W : Nat) : Nat :=
  Nat.findGreatest (fun q => (minWeight pr items items.length q).any (fun w => decide (w ≤ W)))
    (profitTotal pr items.length)

/-- **Correctness of the recurrence-level algorithm.** The walk from row $n$ at the optimal
reachable profit returns a feasible set, its true value, and a set whose total profit is at least
that of every feasible set. -/
theorem walk_optProfit_correct (pr : Nat → Nat) (items : List Item) (W : Nat) :
    let r := walk pr items items.length (optProfit pr items W)
    Feasible items W r.1 ∧ r.2 = totalValue items r.1 ∧
      ∀ chosen : Finset (Fin items.length), Feasible items W chosen →
        totalProfit pr items chosen ≤ totalProfit pr items r.1 := by
  intro r
  have hfit0 : (minWeight pr items items.length 0).any (fun w => decide (w ≤ W)) = true := by
    obtain ⟨w, hw, hle⟩ := minWeight_complete pr items items.length le_rfl ∅
      (by simp [Within])
    rw [show totalProfit pr items ∅ = 0 by simp [totalProfit]] at hw
    rw [Option.any_eq_true]
    exact ⟨w, hw, by simp [totalWeight] at hle; simp; omega⟩
  have hfit := Nat.findGreatest_spec (P := fun q =>
    (minWeight pr items items.length q).any (fun w => decide (w ≤ W)) = true)
    (Nat.zero_le (profitTotal pr items.length)) hfit0
  rw [← optProfit, Option.any_eq_true] at hfit
  obtain ⟨w, hw, hwle⟩ := hfit
  simp only [decide_eq_true_eq] at hwle
  obtain ⟨h1, h2, h3, h4⟩ :=
    walk_correct pr items items.length le_rfl (optProfit pr items W) w hw
  refine ⟨by rw [Feasible, h3]; exact hwle, h4, fun T hT => ?_⟩
  rw [h2]
  obtain ⟨w', hw', hw'le⟩ := minWeight_complete pr items items.length le_rfl T
    (within_length T)
  apply Nat.le_findGreatest (totalProfit_le_profitTotal pr items T)
  rw [Option.any_eq_true]
  exact ⟨w', hw', by simpa using le_trans hw'le hT⟩

/-! ### Word-RAM primitives -/

/-- **Read.** One instruction: the word at address $i$ of an array ($d$ outside it). -/
def rd {α : Type} (a : Array α) (i : Nat) (d : α) : TimeM Nat α := ⟨a[i]?.getD d, 1⟩

/-- **Write the next word.** One instruction: writes $x$ into the next cell of an array being
filled from left to right. -/
def wr {α : Type} (a : Array α) (x : α) : TimeM Nat (Array α) := ⟨a.push x, 1⟩

/-- **Overwrite.** One instruction: writes $x$ at address $i$ (no effect outside the array). -/
def st {α : Type} (a : Array α) (i : Nat) (x : α) : TimeM Nat (Array α) :=
  ⟨a.setIfInBounds i x, 1⟩

/-- **One instruction.** One arithmetic or comparison instruction with result $x$. -/
def op {α : Type} (x : α) : TimeM Nat α := ⟨x, 1⟩

/-- **Two instructions.** A sentinel test followed by an addition, or a sentinel test followed by
a comparison. -/
def op2 {α : Type} (x : α) : TimeM Nat α := ⟨x, 2⟩

@[simp] theorem rd_ret {α : Type} (a : Array α) (i : Nat) (d : α) :
    (rd a i d).ret = a[i]?.getD d := rfl
@[simp] theorem rd_time {α : Type} (a : Array α) (i : Nat) (d : α) : (rd a i d).time = 1 := rfl
@[simp] theorem wr_ret {α : Type} (a : Array α) (x : α) : (wr a x).ret = a.push x := rfl
@[simp] theorem wr_time {α : Type} (a : Array α) (x : α) : (wr a x).time = 1 := rfl
@[simp] theorem st_ret {α : Type} (a : Array α) (i : Nat) (x : α) :
    (st a i x).ret = a.setIfInBounds i x := rfl
@[simp] theorem st_time {α : Type} (a : Array α) (i : Nat) (x : α) : (st a i x).time = 1 := rfl
@[simp] theorem op_ret {α : Type} (x : α) : (op x).ret = x := rfl
@[simp] theorem op_time {α : Type} (x : α) : (op x).time = 1 := rfl
@[simp] theorem op2_ret {α : Type} (x : α) : (op2 x).ret = x := rfl
@[simp] theorem op2_time {α : Type} (x : α) : (op2 x).time = 2 := rfl

/-! ### The word-RAM implementation -/

/-- A table row: entry $p$ is the minimum weight for profit exactly $p$, or `none`. -/
abbrev Row := Array (Option Nat)

/-- **Reading a cell.** Entry $p$ of a row; positions outside the row read as `none`. -/
def cellOf (row : Row) (p : Nat) : Option Nat := row[p]?.getD none

/-- **Row of a table.** Row $k$ of a table; positions outside the table read as the empty
row. -/
def rowAt (table : Array Row) (k : Nat) : Row := table[k]?.getD #[]

/-- **Loading the items.** One pass over the input list: for each item, read its weight and its
value, write them into the weight and value arrays, and follow the next pointer (five
instructions). -/
def loadItems : Array Nat → Array Nat → List Item → TimeM Nat (Array Nat × Array Nat)
  | ws, vs, [] => pure (ws, vs)
  | ws, vs, x :: xs => do
      let w ← op x.weight
      let v ← op x.value
      let ws ← wr ws w
      let vs ← wr vs v
      TimeM.tick 1
      loadItems ws vs xs

/-- **Profit sum.** $\sum_{k < m} p_k$ by $m$ reads and additions. -/
def sumArr (ps : Array Nat) : Nat → TimeM Nat Nat
  | 0 => pure 0
  | k + 1 => do
      let s ← sumArr ps k
      let x ← rd ps k 0
      let s ← op (s + x)
      TimeM.tick 1
      pure s

/-- **A cell of row $0$.** One comparison with $0$ and one selection between the two constants
$0$ and the sentinel. -/
def baseCell (p : Nat) : TimeM Nat (Option Nat) := do
  let z ← op (decide (p = 0))
  op (if z then some 0 else none)

/-- **A cell of row $k + 1$.** Read $A(k, p)$, compare $p_k$ with $p$, and if $p_k \le p$ read
$A(k, p - p_k)$, add $w_k$ unless it is the sentinel, and take the minimum. -/
def relaxCell (pk wk : Nat) (up : Row) (p : Nat) : TimeM Nat (Option Nat) := do
  let skip ← rd up p none
  let fits ← op (decide (pk ≤ p))
  if fits then do
    let q ← op (p - pk)
    let prev ← rd up q none
    let take ← op2 (prev.map (· + wk))
    op (Option.merge min skip take)
  else
    pure skip

/-- **Filling a row.** Computes the cells $0, \dots, c$ from left to right and writes each one,
with one loop-control instruction per cell. -/
def fillRow (cell : Nat → TimeM Nat (Option Nat)) : Nat → TimeM Nat Row
  | 0 => do
      let x ← cell 0
      let row ← wr #[] x
      TimeM.tick 1
      pure row
  | c + 1 => do
      let row ← fillRow cell c
      let x ← cell (c + 1)
      let row ← wr row x
      TimeM.tick 1
      pure row

/-- **Filling the profit-indexed table.** Row $0$ is the base row; row $k + 1$ reads the address
of row $k$, the weight $w_k$ and the profit $p_k$, and fills $P + 1$ cells with `relaxCell`. -/
def buildTable (ws ps : Array Nat) (P : Nat) : Nat → TimeM Nat (Array Row)
  | 0 => do
      let row ← fillRow baseCell P
      wr #[] row
  | k + 1 => do
      let table ← buildTable ws ps P k
      let up ← rd table k #[]
      let wk ← rd ws k 0
      let pk ← rd ps k 0
      let row ← fillRow (relaxCell pk wk up) P
      wr table row

/-- **Scanning the last row.** Inspects the profits $1, \dots, p$ in increasing order and keeps
the largest one whose cell holds a weight at most $W$, and $0$ if there is none: a read, a sentinel
test and a comparison, a selection and a loop-control instruction per profit, and one
loop-control instruction to start. -/
def scan (row : Row) (W : Nat) : Nat → TimeM Nat Nat
  | 0 => do
      TimeM.tick 1
      pure 0
  | p + 1 => do
      let b ← scan row W p
      let x ← rd row (p + 1) none
      let f ← op2 (x.any (fun w => decide (w ≤ W)))
      let b ← op (if f then p + 1 else b)
      TimeM.tick 1
      pure b

/-- **An all-false bit vector** of length $m$, written word by word. -/
def zeros : Nat → TimeM Nat (Array Bool)
  | 0 => pure #[]
  | k + 1 => do
      let a ← zeros k
      let a ← wr a false
      TimeM.tick 1
      pure a

/-- **Reconstruction.** From row $k + 1$ and profit $p$: read the addresses of rows $k + 1$ and
$k$, read and compare $A(k + 1, p)$ and $A(k, p)$; if they differ, read $p_k$, subtract it from
$p$, set bit $k$ of the witness vector, read the value $v_k$ and add it to the running value. -/
def recon (ps vs : Array Nat) (table : Array Row) :
    Nat → Nat → Array Bool → Nat → TimeM Nat (Array Bool × Nat)
  | 0, _, bits, acc => pure (bits, acc)
  | k + 1, p, bits, acc => do
      let hi ← rd table (k + 1) #[]
      let lo ← rd table k #[]
      let a ← rd hi p none
      let b ← rd lo p none
      let same ← op (decide (a = b))
      TimeM.tick 1
      if same then
        recon ps vs table k p bits acc
      else do
        let pk ← rd ps k 0
        let q ← op (p - pk)
        let bits ← st bits k true
        let v ← rd vs k 0
        let acc ← op (acc + v)
        recon ps vs table k q bits acc

/-- **Emitting the witness.** Scans the witness vector at positions $0, \dots, k - 1$: one read and
one loop-control instruction per position, and for every set bit one instruction that links a new
cell holding that index in front of the output list (`Finset.cons`, constant time, with the proof
that the index is new because all earlier indices are smaller). -/
def emit {m : Nat} (bits : Array Bool) :
    (k : Nat) → k ≤ m → TimeM Nat {s : Finset (Fin m) // ∀ j ∈ s, j.val < k}
  | 0, _ => pure ⟨∅, by simp⟩
  | k + 1, hk => do
      let s ← emit bits k (by omega)
      let b ← rd bits k false
      TimeM.tick 1
      if b then do
        TimeM.tick 1
        pure ⟨Finset.cons ⟨k, by omega⟩ s.1 (fun h => by have := s.2 _ h; simp at this),
          fun j hj => by
            rcases Finset.mem_cons.mp hj with rfl | hj
            · simp
            · exact (s.2 j hj).trans (Nat.lt_succ_self k)⟩
      else
        pure ⟨s.1, fun j hj => (s.2 j hj).trans (Nat.lt_succ_self k)⟩

/-- **Profit-indexed knapsack on arrays.** Given the arrays of weights, profits and values of $n$
items and a capacity $W$, compute $P = \sum_k p_k$, fill the $(n + 1) \times (P + 1)$ table, take
the largest $p^\ast \le P$ with $A(n, p^\ast) \le W$, reconstruct the witness as an $n$-bit
vector with its true value, and emit the selected indices as a list (`emit`). The proof
`hn : ws.size = items.length` only types the output indices: every loop bound is the stored
$n$ = `ws.size`. -/
def solveCore (items : List Item) (ws ps vs : Array Nat) (W : Nat)
    (hn : ws.size = items.length) : TimeM Nat (Result items) := do
  let P ← sumArr ps ws.size
  let table ← buildTable ws ps P ws.size
  let last ← rd table ws.size #[]
  let b ← scan last W P
  let bits ← zeros ws.size
  let out ← recon ps vs table ws.size b bits 0
  let s ← emit (m := items.length) out.1 ws.size (by rw [hn])
  pure { chosen := s.1, value := out.2 }

/-! ### Correctness of the implementation -/

theorem loadItems_ret (ws vs : Array Nat) :
    ∀ items : List Item,
      (loadItems ws vs items).ret.1.toList = ws.toList ++ items.map Item.weight ∧
        (loadItems ws vs items).ret.2.toList = vs.toList ++ items.map Item.value := by
  intro items
  induction items generalizing ws vs with
  | nil => simp [loadItems]
  | cons x xs ih =>
      simp only [loadItems, TimeM.ret_bind, op_ret, wr_ret]
      obtain ⟨h1, h2⟩ := ih (ws.push x.weight) (vs.push x.value)
      refine ⟨?_, ?_⟩
      · rw [h1]; simp
      · rw [h2]; simp

theorem loadItems_time (ws vs : Array Nat) :
    ∀ items : List Item, (loadItems ws vs items).time = 5 * items.length := by
  intro items
  induction items generalizing ws vs with
  | nil => rfl
  | cons x xs ih =>
      simp only [loadItems, TimeM.time_bind, op_time, wr_time, TimeM.time_tick, ih,
        List.length_cons]
      omega

private theorem getD_map_getD {l : List Item} {f : Item → Nat} (hf : f ⟨0, 0⟩ = 0) (k : Nat) :
    (l.map f)[k]?.getD 0 = f (l.getD k ⟨0, 0⟩) := by
  rw [List.getElem?_map, List.getD_eq_getElem?_getD]
  cases l[k]? <;> simp [hf]

/-- The loaded weight array stores the weight of every item. -/
theorem loadItems_weight (items : List Item) (k : Nat) :
    (loadItems #[] #[] items).ret.1[k]?.getD 0 = itemWeight items k := by
  rw [← Array.getElem?_toList, (loadItems_ret #[] #[] items).1]
  simpa [itemWeight, List.getD_eq_getElem?_getD] using
    getD_map_getD (l := items) (f := Item.weight) rfl k

/-- The loaded value array stores the value of every item. -/
theorem loadItems_value (items : List Item) (k : Nat) :
    (loadItems #[] #[] items).ret.2[k]?.getD 0 = itemValue items k := by
  rw [← Array.getElem?_toList, (loadItems_ret #[] #[] items).2]
  simpa [itemValue, List.getD_eq_getElem?_getD] using
    getD_map_getD (l := items) (f := Item.value) rfl k

theorem loadItems_size (items : List Item) :
    (loadItems #[] #[] items).ret.1.size = items.length := by
  rw [← Array.length_toList, (loadItems_ret #[] #[] items).1]
  simp

/-- **Loading with its length.** The run of `loadItems` from empty arrays, with the proof that the
weight array has one entry per item attached to its result (same instructions). -/
def loadChecked (items : List Item) :
    TimeM Nat {a : Array Nat × Array Nat // a.1.size = items.length} :=
  ⟨⟨(loadItems #[] #[] items).ret, loadItems_size items⟩, (loadItems #[] #[] items).time⟩

theorem loadChecked_ret (items : List Item) :
    (loadChecked items).ret.1 = (loadItems #[] #[] items).ret := rfl

theorem loadChecked_time (items : List Item) :
    (loadChecked items).time = 5 * items.length := loadItems_time #[] #[] items

theorem sumArr_ret (ps : Array Nat) :
    ∀ k, (sumArr ps k).ret = profitTotal (fun i => ps[i]?.getD 0) k
  | 0 => rfl
  | k + 1 => by
      simp only [sumArr, TimeM.ret_bind, rd_ret, op_ret, TimeM.ret_pure, sumArr_ret ps k,
        profitTotal, Finset.sum_range_succ]

theorem sumArr_time (ps : Array Nat) : ∀ k, (sumArr ps k).time = 3 * k
  | 0 => rfl
  | k + 1 => by
      simp only [sumArr, TimeM.time_bind, rd_time, op_time, TimeM.time_tick, TimeM.time_pure,
        sumArr_time ps k]
      omega

theorem baseCell_ret (p : Nat) : (baseCell p).ret = if p = 0 then some 0 else none := by
  simp [baseCell]

theorem baseCell_time (p : Nat) : (baseCell p).time = 2 := rfl

theorem relaxCell_ret (pk wk : Nat) (up : Row) (p : Nat) :
    (relaxCell pk wk up p).ret = relax pk wk (cellOf up) p := by
  unfold relaxCell relax cellOf
  by_cases h : pk ≤ p
  · simp [h]
  · simp [h, Option.merge_none_right]

theorem relaxCell_time_le (pk wk : Nat) (up : Row) (p : Nat) :
    (relaxCell pk wk up p).time ≤ 7 := by
  unfold relaxCell
  by_cases h : pk ≤ p <;> simp [h]

theorem fillRow_ret (cell : Nat → TimeM Nat (Option Nat)) (c : Nat) :
    (fillRow cell c).ret = ((List.range (c + 1)).map fun p => (cell p).ret).toArray := by
  induction c with
  | zero => simp [fillRow]
  | succ c ih =>
      simp only [fillRow, TimeM.ret_bind, TimeM.ret_pure, wr_ret, ih, List.push_toArray]
      rw [List.range_succ (n := c + 1), List.map_append]
      rfl

theorem fillRow_time_le (cell : Nat → TimeM Nat (Option Nat)) (t : Nat)
    (ht : ∀ p, (cell p).time ≤ t) (c : Nat) : (fillRow cell c).time ≤ (c + 1) * (t + 2) := by
  induction c with
  | zero =>
      simp only [fillRow, TimeM.time_bind, wr_time, TimeM.time_tick, TimeM.time_pure]
      have := ht 0
      omega
  | succ c ih =>
      simp only [fillRow, TimeM.time_bind, wr_time, TimeM.time_tick, TimeM.time_pure]
      have := ht (c + 1)
      rw [Nat.succ_mul (c + 1)]
      omega

/-- The row of exact minimum weights $A(k, 0), \dots, A(k, P)$. -/
def specRow (pr : Nat → Nat) (items : List Item) (P k : Nat) : Row :=
  ((List.range (P + 1)).map (minWeight pr items k)).toArray

theorem cellOf_specRow (pr : Nat → Nat) (items : List Item) {P k q : Nat} (hq : q ≤ P) :
    cellOf (specRow pr items P k) q = minWeight pr items k q := by
  simp [cellOf, specRow, List.getElem?_range (show q < P + 1 by omega)]

private theorem relax_congr (pk wk : Nat) {f g : Nat → Option Nat} {p : Nat}
    (h : ∀ r ≤ p, f r = g r) : relax pk wk f p = relax pk wk g p := by
  simp only [relax, h p le_rfl, h (p - pk) (Nat.sub_le _ _)]

/-- **The computed table is the table of exact minimum weights.** When the weight array stores
the item weights, row $j$ of the array returned by `buildTable` is $A(j, 0), \dots, A(j, P)$
for the profits $p_k$ stored in the profit array. -/
theorem buildTable_ret (items : List Item) (ws ps : Array Nat) (P : Nat)
    (hws : ∀ k, ws[k]?.getD 0 = itemWeight items k) :
    ∀ k, (buildTable ws ps P k).ret =
      ((List.range (k + 1)).map (specRow (fun i => ps[i]?.getD 0) items P)).toArray
  | 0 => by
      simp only [buildTable, TimeM.ret_bind, wr_ret, fillRow_ret, baseCell_ret]
      simp [specRow, minWeight]
  | k + 1 => by
      have ih := buildTable_ret items ws ps P hws k
      simp only [buildTable, TimeM.ret_bind, wr_ret, rd_ret, ih, fillRow_ret, relaxCell_ret,
        List.push_toArray, hws]
      rw [List.range_succ (n := k + 1), List.map_append]
      congr 2
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      have hrow : ((List.range (k + 1)).map
          (specRow (fun i => ps[i]?.getD 0) items P)).toArray[k]?.getD #[] =
          specRow (fun i => ps[i]?.getD 0) items P k := by
        simp
      rw [hrow, specRow]
      congr 1
      apply List.map_congr_left
      intro q hq
      have hq' : q ≤ P := Nat.lt_succ_iff.mp (List.mem_range.mp hq)
      change _ = relax (ps[k]?.getD 0) (itemWeight items k)
        (minWeight (fun i => ps[i]?.getD 0) items k) q
      exact relax_congr _ _ (fun r hr => cellOf_specRow _ items (by omega))

/-- Every cell of the computed table is the exact minimum weight. -/
theorem buildTable_cell (items : List Item) (ws ps : Array Nat) (P : Nat)
    (hws : ∀ k, ws[k]?.getD 0 = itemWeight items k) {n j q : Nat} (hj : j ≤ n) (hq : q ≤ P) :
    cellOf (rowAt (buildTable ws ps P n).ret j) q =
      minWeight (fun i => ps[i]?.getD 0) items j q := by
  rw [buildTable_ret items ws ps P hws n]
  have hrow : rowAt ((List.range (n + 1)).map
      (specRow (fun i => ps[i]?.getD 0) items P)).toArray j =
      specRow (fun i => ps[i]?.getD 0) items P j := by
    simp [rowAt, List.getElem?_range (show j < n + 1 by omega)]
  rw [hrow]
  exact cellOf_specRow _ items hq

theorem buildTable_time_le (ws ps : Array Nat) (P : Nat) :
    ∀ k, (buildTable ws ps P k).time ≤ (k + 1) * (9 * (P + 1) + 4)
  | 0 => by
      simp only [buildTable, TimeM.time_bind, wr_time]
      have := fillRow_time_le baseCell 2 (fun p => (baseCell_time p).le) P
      omega
  | k + 1 => by
      simp only [buildTable, TimeM.time_bind, wr_time, rd_time, rd_ret]
      have h1 := buildTable_time_le ws ps P k
      have h2 := fillRow_time_le (relaxCell (ps[k]?.getD 0) (ws[k]?.getD 0)
        ((buildTable ws ps P k).ret[k]?.getD #[])) 7 (fun p => relaxCell_time_le _ _ _ p) P
      rw [Nat.succ_mul (k + 1)]
      omega

theorem scan_ret (row : Row) (W : Nat) :
    ∀ p, (scan row W p).ret =
      Nat.findGreatest (fun q => (cellOf row q).any (fun w => decide (w ≤ W))) p
  | 0 => by simp [scan]
  | p + 1 => by
      rw [Nat.findGreatest_succ]
      simp only [scan, TimeM.ret_bind, rd_ret, op2_ret, op_ret, TimeM.ret_pure, scan_ret row W p,
        cellOf]
      by_cases h : (row[p + 1]?.getD none).any (fun w => decide (w ≤ W)) = true <;> simp [h]

theorem scan_time (row : Row) (W : Nat) : ∀ p, (scan row W p).time = 5 * p + 1
  | 0 => rfl
  | p + 1 => by
      simp only [scan, TimeM.time_bind, rd_time, op2_time, op_time, TimeM.time_tick,
        TimeM.time_pure, scan_time row W p]
      omega

theorem zeros_ret : ∀ k, (zeros k).ret.toList = List.replicate k false
  | 0 => rfl
  | k + 1 => by
      simp only [zeros, TimeM.ret_bind, wr_ret, TimeM.ret_pure, Array.toList_push, zeros_ret k,
        List.replicate_succ']

theorem zeros_time : ∀ k, (zeros k).time = 2 * k
  | 0 => rfl
  | k + 1 => by
      simp only [zeros, TimeM.time_bind, wr_time, TimeM.time_tick, TimeM.time_pure, zeros_time k]
      omega

theorem emit_ret {m : Nat} (bits : Array Bool) :
    ∀ k (hk : k ≤ m), (emit bits k hk).ret.1 =
      Finset.univ.filter (fun i : Fin m => i.val < k ∧ bits[i.val]?.getD false = true)
  | 0, _ => by simp [emit]
  | k + 1, hk => by
      have ih := emit_ret bits k (Nat.le_of_succ_le hk)
      simp only [emit, TimeM.ret_bind, rd_ret]
      by_cases hb : bits[k]?.getD false = true
      · simp only [hb, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, Finset.cons_eq_insert, ih]
        ext i
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨by simp, hb⟩
          · exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_or_ge i.val k with hlt | hge
          · exact Or.inr ⟨hlt, h2⟩
          · exact Or.inl (Fin.ext (by simp; omega))
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure, ih]
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          rcases Nat.lt_or_ge i.val k with hlt | hge
          · exact hlt
          · have : i.val = k := by omega
            rw [this] at h2
            exact absurd h2 hb

theorem emit_time_le {m : Nat} (bits : Array Bool) :
    ∀ k (hk : k ≤ m), (emit bits k hk).time ≤ 3 * k
  | 0, _ => by simp [emit]
  | k + 1, hk => by
      have ih := emit_time_le bits k (Nat.le_of_succ_le hk)
      simp only [emit, TimeM.time_bind, rd_time, TimeM.time_tick, rd_ret]
      by_cases hb : bits[k]?.getD false = true
      · simp only [hb, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
        omega
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, TimeM.time_pure]
        omega

theorem recon_time_le (ps vs : Array Nat) (table : Array Row) :
    ∀ k p bits acc, (recon ps vs table k p bits acc).time ≤ 11 * k
  | 0, _, _, _ => by simp [recon]
  | k + 1, p, bits, acc => by
      simp only [recon, TimeM.time_bind, rd_time, op_time, TimeM.time_tick]
      split
      · have := recon_time_le ps vs table k p bits acc
        omega
      · simp only [TimeM.time_bind, rd_time, op_time, st_time, rd_ret, op_ret, st_ret]
        have := recon_time_le ps vs table k (p - ps[k]?.getD 0) (bits.setIfInBounds k true)
          (acc + vs[k]?.getD 0)
        omega

/-- **Correctness of the reconstruction.** On a table whose cells are the exact minimum weights,
for $k \le n$, $p \le P$ and a witness vector of length $n$, the walk back from row $k$ adds the
true value of `walk` to the running value and sets exactly the bits of the indices that `walk`
selects. -/
theorem recon_ret (items : List Item) (ps vs : Array Nat) (table : Array Row) (P : Nat)
    (htable : ∀ j q, j ≤ items.length → q ≤ P →
      cellOf (rowAt table j) q = minWeight (fun i => ps[i]?.getD 0) items j q)
    (hvs : ∀ k, vs[k]?.getD 0 = itemValue items k) :
    ∀ k, k ≤ items.length → ∀ p, p ≤ P → ∀ (bits : Array Bool) (acc : Nat),
      bits.size = items.length →
      (recon ps vs table k p bits acc).ret.2 =
          acc + (walk (fun i => ps[i]?.getD 0) items k p).2 ∧
        ∀ i : Fin items.length, (recon ps vs table k p bits acc).ret.1[i.val]?.getD false =
          (bits[i.val]?.getD false ||
            decide (i ∈ (walk (fun i => ps[i]?.getD 0) items k p).1))
  | 0, _, p, _, bits, acc, _ => by simp [recon, walk]
  | k + 1, hk, p, hp, bits, acc, hbits => by
      have ih := recon_ret items ps vs table P htable hvs k (by omega)
      simp only [recon, TimeM.ret_bind, rd_ret, op_ret]
      have hhi : (table[k + 1]?.getD #[])[p]?.getD none =
          minWeight (fun i => ps[i]?.getD 0) items (k + 1) p := htable (k + 1) p hk hp
      have hlo : (table[k]?.getD #[])[p]?.getD none =
          minWeight (fun i => ps[i]?.getD 0) items k p := htable k p (by omega) hp
      simp only [hhi, hlo]
      simp only [walk]
      by_cases heq : minWeight (fun i => ps[i]?.getD 0) items (k + 1) p =
          minWeight (fun i => ps[i]?.getD 0) items k p
      · simp only [heq, decide_true, ↓reduceIte]
        exact ih p hp bits acc hbits
      · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte,
          show k < items.length from by omega, ↓reduceDIte, TimeM.ret_bind, rd_ret, op_ret,
          st_ret]
        obtain ⟨h1, h2⟩ := ih (p - ps[k]?.getD 0) (by omega) (bits.setIfInBounds k true)
          (acc + vs[k]?.getD 0) (by rw [Array.size_setIfInBounds, hbits])
        refine ⟨?_, fun i => ?_⟩
        · rw [h1, hvs k, itemValue_eq items (show k < items.length by omega)]
          omega
        · rw [h2 i, Array.getElem?_setIfInBounds]
          by_cases hik : k = i.val
          · have hin : i ∈ insert (⟨k, by omega⟩ : Fin items.length)
                (walk (fun i => ps[i]?.getD 0) items k (p - ps[k]?.getD 0)).1 :=
              Finset.mem_insert.mpr (Or.inl (Fin.ext hik.symm))
            simp [hik, hbits]
          · have hne : i ≠ (⟨k, by omega⟩ : Fin items.length) :=
              fun h => hik (by rw [h])
            simp [hik, Finset.mem_insert, hne]

/-- **State of the reconstruction.** Starting `recon` at row $k$ with profit $p$, witness vector
`bits` and running value `acc`, the profit, witness vector and running value with which it reaches
row $j \le k$. It takes the same decisions as `recon`. -/
def reconFrom (ps vs : Array Nat) (table : Array Row) (j : Nat) :
    Nat → Nat → Array Bool → Nat → Nat × Array Bool × Nat
  | 0, p, bits, acc => (p, bits, acc)
  | k + 1, p, bits, acc =>
      if k + 1 ≤ j then (p, bits, acc)
      else if (table[k + 1]?.getD #[])[p]?.getD none = (table[k]?.getD #[])[p]?.getD none then
        reconFrom ps vs table j k p bits acc
      else
        reconFrom ps vs table j k (p - ps[k]?.getD 0) (bits.setIfInBounds k true)
          (acc + vs[k]?.getD 0)

/-- **The reconstruction passes through the states of `reconFrom`.** For $j \le k$, running
`recon` from row $k$ gives the same result as running it from row $j$ in the state that
`reconFrom` computes. -/
theorem recon_split (ps vs : Array Nat) (table : Array Row) (j : Nat) :
    ∀ k p bits acc, j ≤ k → (recon ps vs table k p bits acc).ret =
      (recon ps vs table j (reconFrom ps vs table j k p bits acc).1
        (reconFrom ps vs table j k p bits acc).2.1 (reconFrom ps vs table j k p bits acc).2.2).ret
  | 0, p, bits, acc, h => by
      have : j = 0 := by omega
      subst this
      rfl
  | k + 1, p, bits, acc, h => by
      by_cases hj : k + 1 ≤ j
      · have : j = k + 1 := by omega
        subst this
        simp [reconFrom]
      · simp only [reconFrom, hj, ↓reduceIte]
        simp only [recon, TimeM.ret_bind, rd_ret, op_ret]
        by_cases heq : (table[k + 1]?.getD #[])[p]?.getD none = (table[k]?.getD #[])[p]?.getD none
        · simp only [heq, decide_true, ↓reduceIte]
          exact recon_split ps vs table j k p bits acc (by omega)
        · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, rd_ret,
            op_ret, st_ret]
          exact recon_split ps vs table j k _ _ _ (by omega)

/-- The running value of `recon` only grows. -/
theorem le_recon_acc (ps vs : Array Nat) (table : Array Row) :
    ∀ k p bits acc, acc ≤ (recon ps vs table k p bits acc).ret.2
  | 0, _, _, _ => le_rfl
  | k + 1, p, bits, acc => by
      simp only [recon, TimeM.ret_bind, rd_ret, op_ret]
      by_cases heq : (table[k + 1]?.getD #[])[p]?.getD none = (table[k]?.getD #[])[p]?.getD none
      · simp only [heq, decide_true, ↓reduceIte]
        exact le_recon_acc ps vs table k p bits acc
      · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, rd_ret,
          op_ret, st_ret]
        exact le_trans (Nat.le_add_right _ _) (le_recon_acc ps vs table k _ _ _)

/-- The profit index of the reconstruction only decreases. -/
theorem reconFrom_fst_le (ps vs : Array Nat) (table : Array Row) (j : Nat) :
    ∀ k p bits acc, (reconFrom ps vs table j k p bits acc).1 ≤ p
  | 0, _, _, _ => le_rfl
  | k + 1, p, bits, acc => by
      simp only [reconFrom]
      split
      · exact le_rfl
      · split
        · exact reconFrom_fst_le ps vs table j k p bits acc
        · exact le_trans (reconFrom_fst_le ps vs table j k _ _ _) (Nat.sub_le _ _)

/-- The reconstruction keeps the length of the witness vector. -/
theorem reconFrom_bits_size (ps vs : Array Nat) (table : Array Row) (j : Nat) :
    ∀ k p bits acc, (reconFrom ps vs table j k p bits acc).2.1.size = bits.size
  | 0, _, _, _ => rfl
  | k + 1, p, bits, acc => by
      simp only [reconFrom]
      split
      · rfl
      · split
        · exact reconFrom_bits_size ps vs table j k p bits acc
        · rw [reconFrom_bits_size ps vs table j k _ _ _, Array.size_setIfInBounds]

/-- Every intermediate running value of the reconstruction is at most its final value. -/
theorem reconFrom_acc_le (ps vs : Array Nat) (table : Array Row) {j k : Nat} (h : j ≤ k)
    (p : Nat) (bits : Array Bool) (acc : Nat) :
    (reconFrom ps vs table j k p bits acc).2.2 ≤ (recon ps vs table k p bits acc).ret.2 := by
  rw [recon_split ps vs table j k p bits acc h]
  exact le_recon_acc ps vs table j _ _ _

/-- **Correctness of the profit-indexed knapsack algorithm on arrays.** Let the weight and value
arrays store the item weights and values, and let $p_k$ be the $k$-th entry of the profit array.
Then the set $S$ returned by `solveCore` is feasible for $W$, its reported value is its true total
value, and every feasible set $T$ has total profit at most that of $S$. The returned set is the
one selected by `walk` at the optimal reachable profit. -/
theorem solveCore_correct (items : List Item) (ws ps vs : Array Nat) (W : Nat)
    (hn : ws.size = items.length) (hws : ∀ k, ws[k]?.getD 0 = itemWeight items k)
    (hvs : ∀ k, vs[k]?.getD 0 = itemValue items k) :
    let result := (solveCore items ws ps vs W hn).ret
    result.chosen =
        (walk (fun i => ps[i]?.getD 0) items items.length
          (optProfit (fun i => ps[i]?.getD 0) items W)).1 ∧
      Feasible items W result.chosen ∧
      result.value = totalValue items result.chosen ∧
      ∀ chosen : Finset (Fin items.length), Feasible items W chosen →
        totalProfit (fun i => ps[i]?.getD 0) items chosen ≤
          totalProfit (fun i => ps[i]?.getD 0) items result.chosen := by
  intro result
  set pr : Nat → Nat := fun i => ps[i]?.getD 0 with hpr
  set P := profitTotal pr items.length with hP
  set table := (buildTable ws ps P items.length).ret with htable_def
  have htable : ∀ j q, j ≤ items.length → q ≤ P →
      cellOf (rowAt table j) q = minWeight pr items j q :=
    fun j q hj hq => buildTable_cell items ws ps P hws hj hq
  have hlast : rowAt table items.length = specRow pr items P items.length := by
    rw [htable_def, buildTable_ret items ws ps P hws items.length]
    simp [rowAt]
    rfl
  have hbest : (scan (rowAt table items.length) W P).ret = optProfit pr items W := by
    rw [scan_ret, optProfit, ← hP]
    exact findGreatest_congr_le fun q hq => by rw [htable _ _ le_rfl hq]
  have hb1 : optProfit pr items W ≤ P := Nat.findGreatest_le _
  have hzeros : (zeros items.length).ret.size = items.length := by
    rw [← Array.length_toList, zeros_ret]; simp
  obtain ⟨hr1, hr2⟩ := recon_ret items ps vs table P htable hvs items.length le_rfl
    (optProfit pr items W) hb1 (zeros items.length).ret 0 hzeros
  rw [← hpr] at hr1 hr2
  obtain ⟨hw1, hw2, hw3⟩ := walk_optProfit_correct pr items W
  have hchosen : result.chosen = (walk pr items items.length (optProfit pr items W)).1 := by
    simp only [result, solveCore, TimeM.ret_bind, TimeM.ret_pure, emit_ret]
    simp only [sumArr_ret, rd_ret, hn, ← hpr, ← hP, ← htable_def, Fin.is_lt, true_and]
    rw [show (table[items.length]?.getD #[]) = rowAt table items.length from rfl, hbest]
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr2 i]
    have hz : (zeros items.length).ret[i.val]?.getD false = false := by
      rw [← Array.getElem?_toList, zeros_ret]
      simp
    simp [hz]
  have hvalue : result.value = (walk pr items items.length (optProfit pr items W)).2 := by
    simp only [result, solveCore, TimeM.ret_bind, TimeM.ret_pure]
    simp only [sumArr_ret, rd_ret, hn, ← hpr, ← hP, ← htable_def]
    rw [show (table[items.length]?.getD #[]) = rowAt table items.length from rfl, hbest, hr1]
    omega
  refine ⟨hchosen, ?_, ?_, ?_⟩
  · rw [hchosen]; exact hw1
  · rw [hvalue, hchosen]; exact hw2
  · intro T hT
    rw [hchosen]
    exact hw3 T hT

/-- **Instruction count of the profit-indexed algorithm on arrays.** With $P = \sum_k p_k$, the
algorithm executes at most $14 (n + 1)(P + 1) + 23 n + 6$ word-RAM instructions, including the
emission of the output list; the bound does not depend on the capacity. -/
theorem solveCore_time_le (items : List Item) (ws ps vs : Array Nat) (W : Nat)
    (hn : ws.size = items.length) :
    (solveCore items ws ps vs W hn).time ≤
      14 * (ws.size + 1) * (profitTotal (fun i => ps[i]?.getD 0) ws.size + 1) +
        23 * ws.size + 6 := by
  simp only [solveCore, TimeM.time_bind, TimeM.time_pure, sumArr_time, rd_time, scan_time,
    zeros_time, sumArr_ret, rd_ret]
  have h6 := emit_time_le (m := items.length)
    (recon ps vs (buildTable ws ps (profitTotal (fun i => ps[i]?.getD 0) ws.size) ws.size).ret
      ws.size (scan ((buildTable ws ps (profitTotal (fun i => ps[i]?.getD 0) ws.size)
        ws.size).ret[ws.size]?.getD #[]) W (profitTotal (fun i => ps[i]?.getD 0) ws.size)).ret
      (zeros ws.size).ret 0).ret.1 ws.size (by rw [hn])
  set P := profitTotal (fun i => ps[i]?.getD 0) ws.size
  have h1 := buildTable_time_le ws ps P ws.size
  have h2 := recon_time_le ps vs (buildTable ws ps P ws.size).ret ws.size
    (scan ((buildTable ws ps P ws.size).ret[ws.size]?.getD #[]) W P).ret
    (zeros ws.size).ret 0
  have h3 : (ws.size + 1) * (9 * (P + 1) + 4) =
      9 * ((ws.size + 1) * (P + 1)) + 4 * ws.size + 4 := by
    ring
  have h4 : P + 1 ≤ (ws.size + 1) * (P + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have h5 : 14 * (ws.size + 1) * (P + 1) = 14 * ((ws.size + 1) * (P + 1)) := by ring
  omega

/-- **Word bound.** With $P = \sum_{k < n} p_k$, the number
$(n + 1)(P + 1) + \sum_i w_i + \sum_i v_i + W$. -/
def wordBound (pr : Nat → Nat) (items : List Item) (W : Nat) : Nat :=
  (items.length + 1) * (profitTotal pr items.length + 1) + totalWeight items Finset.univ +
    totalValue items Finset.univ + W

private theorem le_totalWeight_univ (items : List Item) (S : Finset (Fin items.length)) :
    totalWeight items S ≤ totalWeight items Finset.univ :=
  Finset.sum_le_sum_of_subset (Finset.subset_univ S)

private theorem le_totalValue_univ (items : List Item) (S : Finset (Fin items.length)) :
    totalValue items S ≤ totalValue items Finset.univ :=
  Finset.sum_le_sum_of_subset (Finset.subset_univ S)

/-- **Quantities of an instance below the word bound.** For items with profits $p_k$, the
following are at most `wordBound`: $n + 1$, $P + 1$ and $(n + 1)(P + 1)$; the capacity; every
weight $w_k$, value $v_k$ and profit $p_k$ of an item; for $k \le n$, every reachable entry
$A(k, q)$ of the recurrence plus $w_k$ (for $k < n$); and the total value of every selection.
This is a statement about the instance and the recurrence; `solveCore_run_bounds` states the
bounds for the values of a run of `solveCore`. -/
theorem le_wordBound (pr : Nat → Nat) (items : List Item) (W : Nat) :
    let B := wordBound pr items W
    items.length + 1 ≤ B ∧ profitTotal pr items.length + 1 ≤ B ∧
      (items.length + 1) * (profitTotal pr items.length + 1) ≤ B ∧ W ≤ B ∧
      (∀ k < items.length, itemWeight items k ≤ B ∧ itemValue items k ≤ B ∧ pr k ≤ B) ∧
      (∀ k ≤ items.length, ∀ q w, minWeight pr items k q = some w →
        w + (if k < items.length then itemWeight items k else 0) ≤ B) ∧
      (∀ S : Finset (Fin items.length), totalValue items S ≤ B) := by
  intro B
  have hcells : (items.length + 1) * (profitTotal pr items.length + 1) ≤ B := by
    simp only [B, wordBound]; omega
  have hn : items.length + 1 ≤ (items.length + 1) * (profitTotal pr items.length + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hP : profitTotal pr items.length + 1 ≤
      (items.length + 1) * (profitTotal pr items.length + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨by omega, by omega, hcells, by simp only [B, wordBound]; omega, ?_, ?_, ?_⟩
  · intro k hk
    have hw : itemWeight items k ≤ totalWeight items Finset.univ := by
      rw [itemWeight_eq items hk]
      exact Finset.single_le_sum (f := fun j => (items.get j).weight)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨k, hk⟩ : Fin items.length))
    have hv : itemValue items k ≤ totalValue items Finset.univ := by
      rw [itemValue_eq items hk]
      exact Finset.single_le_sum (f := fun j => (items.get j).value)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨k, hk⟩ : Fin items.length))
    have hp : pr k ≤ profitTotal pr items.length := by
      have := totalProfit_le_profitTotal pr items {⟨k, hk⟩}
      simpa [totalProfit] using this
    refine ⟨?_, ?_, ?_⟩ <;> simp only [B, wordBound] <;> omega
  · intro k hk q w h
    obtain ⟨S, hS, -, hw⟩ := minWeight_sound pr items k hk q w h
    have hle : w + (if k < items.length then itemWeight items k else 0) ≤
        totalWeight items Finset.univ := by
      split
      · rename_i hlt
        have hnot : (⟨k, hlt⟩ : Fin items.length) ∉ S := not_mem_of_within hS _ le_rfl
        have := le_totalWeight_univ items (insert ⟨k, hlt⟩ S)
        rw [totalWeight_insert _ _ _ hnot, hw, ← itemWeight_eq items hlt] at this
        omega
      · have := le_totalWeight_univ items S
        omega
    simp only [B, wordBound]
    omega
  · intro S
    have := le_totalValue_univ items S
    simp only [B, wordBound]
    omega

/-- **A run of `solveCore` within a bound.** Memory is a fixed set of separately indexed arrays:
the weight, profit and value arrays, the table (an array of $n + 1$ rows, each an array of
$P + 1$ cells), the witness vector and the output list. `RunWithin ws ps vs W B` says that every
index into these arrays and every value that the run of `solveCore` on the arrays `ws`, `ps`,
`vs` (with $n$ = `ws.size`) and capacity $W$ stores, reads, compares or computes is at most $B$:
* $n + 1$, which bounds every item index and row index, and $(n + 1)(P + 1)$, which bounds every
  column index and the number of cells, where $P$ is the profit sum the run computes; the
  capacity;
* every partial profit sum of `sumArr`, and every weight, profit and value read at an index
  below $n$;
* the table has $n + 1$ rows of $P + 1$ cells each, and every cell holding a weight $w$ at row
  $j$ satisfies $w + w_j \le B$ for $j < n$ (the candidate that `relaxCell` forms from it) and
  $w \le B$ for $j = n$;
* every intermediate result of the scan of the last row is at most $P$;
* at every row $j \le n$, the state of the reconstruction has profit index at most $P$, running
  value at most $B$ and a witness vector of length $n$; and the final value is at most $B$.
No flat address space is assumed: an address is an array together with an index into it. -/
def RunWithin (ws ps vs : Array Nat) (W B : Nat) : Prop :=
  let n := ws.size
  let P := (sumArr ps n).ret
  let table := (buildTable ws ps P n).ret
  let b := (scan (table[n]?.getD #[]) W P).ret
  let bits := (zeros n).ret
  n + 1 ≤ B ∧ (n + 1) * (P + 1) ≤ B ∧ W ≤ B ∧
    (∀ k ≤ n, (sumArr ps k).ret ≤ B) ∧
    (∀ k < n, ws[k]?.getD 0 ≤ B ∧ ps[k]?.getD 0 ≤ B ∧ vs[k]?.getD 0 ≤ B) ∧
    table.size = n + 1 ∧ (∀ j ≤ n, (table[j]?.getD #[]).size = P + 1) ∧
    (∀ j ≤ n, ∀ q ≤ P, ∀ w, (table[j]?.getD #[])[q]?.getD none = some w →
      w + (if j < n then ws[j]?.getD 0 else 0) ≤ B) ∧
    (∀ p ≤ P, (scan (table[n]?.getD #[]) W p).ret ≤ P) ∧
    (∀ j ≤ n, (reconFrom ps vs table j n b bits 0).1 ≤ P ∧
      (reconFrom ps vs table j n b bits 0).2.2 ≤ B ∧
      (reconFrom ps vs table j n b bits 0).2.1.size = n) ∧
    (recon ps vs table n b bits 0).ret.2 ≤ B

/-- A run within a bound is within every larger bound. -/
theorem RunWithin.mono {ws ps vs : Array Nat} {W B B' : Nat} (h : RunWithin ws ps vs W B)
    (hB : B ≤ B') : RunWithin ws ps vs W B' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨by omega, by omega, by omega, fun k hk => (h4 k hk).trans hB,
    fun k hk => ⟨(h5 k hk).1.trans hB, (h5 k hk).2.1.trans hB, (h5 k hk).2.2.trans hB⟩,
    h6, h7, fun j hj q hq w hw => (h8 j hj q hq w hw).trans hB, h9,
    fun j hj => ⟨(h10 j hj).1, (h10 j hj).2.1.trans hB, (h10 j hj).2.2⟩, h11.trans hB⟩

/-- **Operand and index bounds of a run of `solveCore`.** When the weight and value arrays store
the item weights and values, the run of `solveCore` on any profit array is within `wordBound`
of the profits read from that array. So a word RAM with separately indexed arrays whose words
hold `wordBound` runs `solveCore` without overflow. -/
theorem solveCore_run_bounds (items : List Item) (ws ps vs : Array Nat) (W : Nat)
    (hn : ws.size = items.length) (hws : ∀ k, ws[k]?.getD 0 = itemWeight items k)
    (hvs : ∀ k, vs[k]?.getD 0 = itemValue items k) :
    RunWithin ws ps vs W (wordBound (fun i => ps[i]?.getD 0) items W) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := le_wordBound (fun i => ps[i]?.getD 0) items W
  have hP : (sumArr ps items.length).ret = profitTotal (fun i => ps[i]?.getD 0) items.length := by
    rw [sumArr_ret]
  have htab := buildTable_ret items ws ps (profitTotal (fun i => ps[i]?.getD 0) items.length) hws
    items.length
  obtain ⟨-, -, hS2, -⟩ := solveCore_correct items ws ps vs W hn hws hvs
  have hfinal : (recon ps vs (buildTable ws ps (profitTotal (fun i => ps[i]?.getD 0)
      items.length) items.length).ret items.length (scan ((buildTable ws ps
      (profitTotal (fun i => ps[i]?.getD 0) items.length) items.length).ret[items.length]?.getD
      #[]) W (profitTotal (fun i => ps[i]?.getD 0) items.length)).ret
      (zeros items.length).ret 0).ret.2 ≤ wordBound (fun i => ps[i]?.getD 0) items W := by
    have hv : (solveCore items ws ps vs W hn).ret.value ≤
        wordBound (fun i => ps[i]?.getD 0) items W := by
      rw [hS2]; exact b7 _
    simpa only [solveCore, TimeM.ret_bind, TimeM.ret_pure, rd_ret, hn, hP] using hv
  have hb : (scan ((buildTable ws ps (profitTotal (fun i => ps[i]?.getD 0) items.length)
      items.length).ret[items.length]?.getD #[]) W
      (profitTotal (fun i => ps[i]?.getD 0) items.length)).ret ≤
      profitTotal (fun i => ps[i]?.getD 0) items.length := by
    rw [scan_ret]; exact Nat.findGreatest_le _
  simp only [RunWithin, hn, hP]
  refine ⟨b1, b3, b4, fun k hk => ?_, fun k hk => ?_, ?_, fun j hj => ?_,
    fun j hj q hq w hw => ?_, fun p hp => ?_, fun j hj => ?_, hfinal⟩
  · rw [sumArr_ret]
    exact le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono hk)) (Nat.le_of_succ_le b2)
  · rw [hws, hvs]
    exact ⟨(b5 k hk).1, (b5 k hk).2.2, (b5 k hk).2.1⟩
  · rw [htab]; simp
  · rw [htab]
    simp [List.getElem?_range (show j < items.length + 1 by omega), specRow]
  · have h := buildTable_cell items ws ps _ hws hj hq
    simp only [cellOf, rowAt] at h
    rw [h] at hw
    simpa only [hws] using b6 j hj q w hw
  · rw [scan_ret]; exact (Nat.findGreatest_le _).trans hp
  · refine ⟨(reconFrom_fst_le ps vs _ j items.length _ _ 0).trans hb,
      (reconFrom_acc_le ps vs _ hj _ _ 0).trans hfinal, ?_⟩
    rw [reconFrom_bits_size, ← Array.length_toList, zeros_ret]; simp

/-- **Exact profit-indexed knapsack.** Loads the item list into arrays and runs `solveCore` with
the values as profits. -/
def solve (items : List Item) (capacity : Nat) : TimeM Nat (Result items) := do
  let a ← loadChecked items
  solveCore items a.1.1 a.1.2 a.1.2 capacity a.2

/-- **Correctness of the exact profit-indexed knapsack algorithm.** The set returned by `solve`
is feasible, its reported value is its true total value, and no feasible set has a larger total
value. -/
theorem solve_correct (items : List Item) (capacity : Nat) :
    let result := (solve items capacity).ret
    Feasible items capacity result.chosen ∧
      result.value = totalValue items result.chosen ∧
      ∀ chosen : Finset (Fin items.length), Feasible items capacity chosen →
        totalValue items chosen ≤ result.value := by
  have hn := loadItems_size items
  obtain ⟨-, h1, h2, h3⟩ := solveCore_correct items (loadItems #[] #[] items).ret.1
    (loadItems #[] #[] items).ret.2 (loadItems #[] #[] items).ret.2 capacity hn
    (loadItems_weight items) (loadItems_value items)
  have hprofit : ∀ T : Finset (Fin items.length),
      totalProfit (fun i => (loadItems #[] #[] items).ret.2[i]?.getD 0) items T =
        totalValue items T := by
    intro T
    unfold totalProfit totalValue
    refine Finset.sum_congr rfl fun i _ => ?_
    change (loadItems #[] #[] items).ret.2[i.val]?.getD 0 = (items.get i).value
    rw [loadItems_value, itemValue_eq items i.isLt]
  simp only [solve, TimeM.ret_bind, loadChecked]
  refine ⟨h1, h2, fun T hT => ?_⟩
  have := h3 T hT
  rw [hprofit, hprofit] at this
  rw [h2]
  exact this

/-- **Instruction count of the exact algorithm.** With $V = \sum_i v_i$, `solve` executes at most
$14 (n + 1)(V + 1) + 28 n + 6$ word-RAM instructions, including $5n$ for loading the list. -/
theorem solve_time_le (items : List Item) (capacity : Nat) :
    (solve items capacity).time ≤
      14 * (items.length + 1) * (profitTotal (itemValue items) items.length + 1) +
        28 * items.length + 6 := by
  simp only [solve, TimeM.time_bind, loadChecked, loadItems_time]
  have h := solveCore_time_le items (loadItems #[] #[] items).ret.1
    (loadItems #[] #[] items).ret.2 (loadItems #[] #[] items).ret.2 capacity (loadItems_size items)
  rw [loadItems_size] at h
  have hP : profitTotal (fun i => (loadItems #[] #[] items).ret.2[i]?.getD 0) items.length =
      profitTotal (itemValue items) items.length := by
    unfold profitTotal
    exact Finset.sum_congr rfl fun i _ => loadItems_value items i
  rw [hP] at h
  omega

/-- **Agreement with the capacity-indexed program.** `solve` reports the same optimum value as
`Knapsack.solve`. -/
theorem solve_value_eq_knapsack_solve (items : List Item) (capacity : Nat) :
    (solve items capacity).ret.value = (Knapsack.solve items capacity).ret.value := by
  obtain ⟨h1, h2, h3⟩ := solve_correct items capacity
  obtain ⟨k1, k2, k3⟩ := Knapsack.solve_correct items capacity
  apply le_antisymm
  · rw [h2]; exact k3 _ h1
  · rw [k2]; exact h3 _ k1

end Cslib.Algorithms.Lean.TimeM.Knapsack.ProfitDP
