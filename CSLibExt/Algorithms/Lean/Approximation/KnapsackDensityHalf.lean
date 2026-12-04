/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.KnapsackDensity

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-!
# Half-approximation for zero-one knapsack by density

For the items `xᵢ = (wᵢ, vᵢ)` of `CSLibExt.Algorithms.Lean.DynamicProgramming.Knapsack` and a
capacity `W`, the algorithm `densityHalf` returns the better of two feasible sets:

* the *density prefix* (`greedyPrefix`): along the density order of the items of weight at most
  `W` (`densityOrder`), take items while they fit and stop at the first item that does not fit;
* the *best singleton* (`bestSingleton`): a single most valuable item of weight at most `W`, the
  first one in index order on ties, or the empty set if every item weighs more than `W`.

On a tie the prefix is returned. Main results:

* `densityHalf_feasible` and `densityHalf_value`: the returned set is feasible and its reported
  value is its total value.
* `densityHalf_approx`: with positive weights, every feasible set has total value at most twice
  the returned value. The proof bounds the greedy fractional value of
  `CSLibExt.Algorithms.Lean.Approximation.KnapsackDensity` by the value of the prefix plus the
  value of one retained item (`fracValue_fracFill_le_add`), and the fractional value bounds every
  feasible set (`totalValue_le_fracValue_fracGreedy`).
* `solve_value_le_two_mul_densityHalf` and `densityHalf_value_le_solve`: in terms of the
  optimum computed by the verified dynamic program `solve`, `OPT ≤ 2 · returned ≤ 2 · OPT`.
* `greedyPrefix_loss`: the prefix alone has no constant guarantee: for `W > 2` and the items
  `(1, 2), (W, W)` the prefix is worth `2` while the second item alone is feasible and worth `W`.

## References

* T. Roughgarden, *CS364A: Algorithmic Game Theory*, Lecture 4, Stanford University, Fall 2013,
  Section 2, Theorem 2.1 (the better of the greedy prefix and the most valuable item is a
  half-approximation).
* D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
  University Press, 2011, Exercise 3.1.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.TimeM.Knapsack

variable (items : List Item)

/-- **Prefix along an order.** For an order $o$ of positions and a capacity $c$, the prefix takes
the head $i$ of $o$ and continues with capacity $c - w_i$ if $w_i \le c$, and otherwise stops. -/
def densityPrefix : List (Fin items.length) → Nat → Finset (Fin items.length)
  | [], _ => ∅
  | i :: rest, c =>
      if (items.get i).weight ≤ c then
        insert i (densityPrefix rest (c - (items.get i).weight))
      else ∅

/-- **Greedy density prefix.** The prefix of capacity $W$ along the density order of the items
of weight at most $W$. -/
def greedyPrefix (capacity : Nat) : Finset (Fin items.length) :=
  densityPrefix items (densityOrder items capacity) capacity

/-- **Most valuable position of a list.** The first position of largest value in a list, or
`none` for the empty list. -/
def bestOf : List (Fin items.length) → Option (Fin items.length)
  | [] => none
  | j :: l =>
      match bestOf l with
      | none => some j
      | some b => if (items.get b).value ≤ (items.get j).value then some j else some b

/-- **Best feasible singleton.** The set $\{j\}$ for the first position $j$ of largest value among
the items of weight at most $W$, or the empty set if there is no such item. -/
def bestSingleton (capacity : Nat) : Finset (Fin items.length) :=
  match bestOf items (fittingPositions items capacity) with
  | none => ∅
  | some j => {j}

/-- **The most valuable position lies in the list.** -/
theorem mem_of_bestOf_eq_some {l : List (Fin items.length)} {m : Fin items.length}
    (h : bestOf items l = some m) : m ∈ l := by
  induction l generalizing m with
  | nil => simp [bestOf] at h
  | cons j l ih =>
      simp only [bestOf] at h
      split at h
      · cases h
        exact List.mem_cons_self
      · rename_i b hb
        split_ifs at h
        · cases h
          exact List.mem_cons_self
        · cases h
          exact List.mem_cons_of_mem j (ih hb)

/-- **Lists with a position have a most valuable position.** -/
theorem bestOf_ne_none {l : List (Fin items.length)} (h : l ≠ []) : bestOf items l ≠ none := by
  cases l with
  | nil => exact absurd rfl h
  | cons j l =>
      simp only [bestOf]
      split
      · simp
      · split_ifs <;> simp

/-- **The most valuable position dominates the list.** -/
theorem le_of_bestOf_eq_some {l : List (Fin items.length)} {m : Fin items.length}
    (h : bestOf items l = some m) {j : Fin items.length} (hj : j ∈ l) :
    (items.get j).value ≤ (items.get m).value := by
  induction l generalizing m with
  | nil => simp at hj
  | cons a l ih =>
      simp only [bestOf] at h
      split at h
      · rename_i hnone
        cases h
        rcases List.mem_cons.mp hj with rfl | hj
        · exact le_rfl
        · exact absurd hnone (bestOf_ne_none items (List.ne_nil_of_mem hj))
      · rename_i b hb
        split_ifs at h with hba
        · cases h
          rcases List.mem_cons.mp hj with rfl | hj
          · exact le_rfl
          · exact (ih hb hj).trans hba
        · cases h
          rcases List.mem_cons.mp hj with rfl | hj
          · exact (Nat.lt_of_not_le hba).le
          · exact ih hb hj

/-- **Density half-approximation.** For knapsack items and a capacity $W$, return the greedy
density prefix if its total value is at least that of the best feasible singleton, and the best
feasible singleton otherwise, together with the total value of the returned set. -/
def densityHalf (capacity : Nat) : Result items :=
  if totalValue items (bestSingleton items capacity) ≤
      totalValue items (greedyPrefix items capacity) then
    ⟨greedyPrefix items capacity, totalValue items (greedyPrefix items capacity)⟩
  else ⟨bestSingleton items capacity, totalValue items (bestSingleton items capacity)⟩

/-- **The prefix lies in its order.** -/
theorem densityPrefix_subset (ord : List (Fin items.length)) (c : Nat) {j : Fin items.length}
    (hj : j ∈ densityPrefix items ord c) : j ∈ ord := by
  induction ord generalizing c with
  | nil => simp [densityPrefix] at hj
  | cons i rest ih =>
      simp only [densityPrefix] at hj
      split_ifs at hj
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem i (ih _ hj)
      · simp at hj

private theorem totalWeight_insert' {i : Fin items.length} {s : Finset (Fin items.length)}
    (hi : i ∉ s) : totalWeight items (insert i s) = (items.get i).weight + totalWeight items s :=
  Finset.sum_insert hi

private theorem totalValue_insert' {i : Fin items.length} {s : Finset (Fin items.length)}
    (hi : i ∉ s) : totalValue items (insert i s) = (items.get i).value + totalValue items s :=
  Finset.sum_insert hi

/-- **The prefix respects the capacity.** -/
theorem densityPrefix_feasible (ord : List (Fin items.length)) (hnd : ord.Nodup) (c : Nat) :
    Feasible items c (densityPrefix items ord c) := by
  induction ord generalizing c with
  | nil => simp [Feasible, totalWeight, densityPrefix]
  | cons i rest ih =>
      rw [List.nodup_cons] at hnd
      unfold Feasible
      simp only [densityPrefix]
      split_ifs with hw
      · have hi : i ∉ densityPrefix items rest (c - (items.get i).weight) :=
          fun h => hnd.1 (densityPrefix_subset items rest _ h)
        rw [totalWeight_insert' items hi]
        have := ih hnd.2 (c - (items.get i).weight)
        unfold Feasible at this
        omega
      · simp [totalWeight]

/-- **Fractional fill versus prefix.** For a duplicate-free order $o$ whose items all have value at
most $M$, the fractional fill of capacity $c$ along $o$ has value at most the total value of the
prefix of capacity $c$ along $o$ plus $M$. -/
theorem fracValue_fracFill_le_add {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ord : List (Fin items.length)) (hnd : ord.Nodup) (c : Nat) (M : Nat)
    (hM : ∀ j ∈ ord, (items.get j).value ≤ M) :
    fracValue items (fracFill items K ord c) ≤
      (totalValue items (densityPrefix items ord c) : K) + M := by
  induction ord generalizing c with
  | nil => simp [fracValue, fracFill, densityPrefix, totalValue]
  | cons i rest ih =>
      rw [List.nodup_cons] at hnd
      have hMr : ∀ j ∈ rest, (items.get j).value ≤ M := fun j hj =>
        hM j (List.mem_cons_of_mem i hj)
      by_cases hw : (items.get i).weight ≤ c
      · have hi : i ∉ densityPrefix items rest (c - (items.get i).weight) :=
          fun h => hnd.1 (densityPrefix_subset items rest _ h)
        have hval := fracValue_fracFill_cons_of_le (K := K) items i rest c hnd.1 hw
        have hpre : densityPrefix items (i :: rest) c =
            insert i (densityPrefix items rest (c - (items.get i).weight)) := by
          simp only [densityPrefix, hw, ite_true]
        rw [hval, hpre, totalValue_insert' items hi]
        have := ih hnd.2 (c - (items.get i).weight) hMr
        push_cast
        linarith
      · have hpos : (0 : K) < (items.get i).weight := by
          exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le c) (Nat.lt_of_not_le hw)
        have hc : (c : K) / (items.get i).weight ≤ 1 :=
          (div_le_one hpos).mpr (by exact_mod_cast (Nat.lt_of_not_le hw).le)
        have hval := fracValue_fracFill_cons_of_lt (K := K) items i rest c hw
        have hpre : densityPrefix items (i :: rest) c = ∅ := by
          simp only [densityPrefix, hw, ite_false]
        rw [hval, hpre]
        have hvi : ((items.get i).value : K) ≤ M := by
          exact_mod_cast hM i List.mem_cons_self
        have hv0 : (0 : K) ≤ (items.get i).value := Nat.cast_nonneg _
        have : (c : K) / (items.get i).weight * (items.get i).value ≤ (items.get i).value := by
          nlinarith [div_nonneg (Nat.cast_nonneg (α := K) c) hpos.le]
        simp only [totalValue, Finset.sum_empty, Nat.cast_zero, zero_add]
        linarith

/-- **The best singleton is feasible.** -/
theorem bestSingleton_feasible (capacity : Nat) :
    Feasible items capacity (bestSingleton items capacity) := by
  unfold bestSingleton
  split
  · simp [Feasible, totalWeight]
  · rename_i j hj
    have hmem := mem_of_bestOf_eq_some items hj
    simp only [fittingPositions, List.mem_filter, decide_eq_true_eq] at hmem
    simpa [Feasible, totalWeight] using hmem.2

/-- **The best singleton dominates every retained item.** Every item of weight at most $W$ has
value at most the total value of the best feasible singleton. -/
theorem value_le_bestSingleton (capacity : Nat) {j : Fin items.length}
    (hj : (items.get j).weight ≤ capacity) :
    (items.get j).value ≤ totalValue items (bestSingleton items capacity) := by
  have hjr : j ∈ fittingPositions items capacity := by
    simp only [fittingPositions, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact hj
  unfold bestSingleton
  split
  · rename_i hnone
    exact absurd hnone (bestOf_ne_none items (List.ne_nil_of_mem hjr))
  · rename_i m hm
    simpa [totalValue] using le_of_bestOf_eq_some items hm hjr

/-- **The greedy prefix is feasible.** -/
theorem greedyPrefix_feasible (capacity : Nat) :
    Feasible items capacity (greedyPrefix items capacity) :=
  densityPrefix_feasible items _ (nodup_densityOrder items capacity) capacity

/-- **Feasibility of the density half-approximation.** -/
theorem densityHalf_feasible (capacity : Nat) :
    Feasible items capacity (densityHalf items capacity).chosen := by
  unfold densityHalf
  split_ifs
  · exact greedyPrefix_feasible items capacity
  · exact bestSingleton_feasible items capacity

/-- **The reported value is the value of the returned set.** -/
theorem densityHalf_value (capacity : Nat) :
    (densityHalf items capacity).value = totalValue items (densityHalf items capacity).chosen := by
  unfold densityHalf
  split_ifs <;> rfl

/-- **The returned value is the larger of the two candidates.** -/
theorem densityHalf_value_eq_max (capacity : Nat) :
    (densityHalf items capacity).value =
      max (totalValue items (greedyPrefix items capacity))
        (totalValue items (bestSingleton items capacity)) := by
  unfold densityHalf
  split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (Nat.le_of_lt (Nat.lt_of_not_le h))).symm

/-- **Density half-approximation guarantee.** For knapsack items with positive weights and a
capacity $W$, every feasible set of items has total value at most twice the value returned by
`densityHalf`. -/
theorem densityHalf_approx (hpos : ∀ x ∈ items, 0 < x.weight) (capacity : Nat)
    {chosen : Finset (Fin items.length)} (h : Feasible items capacity chosen) :
    totalValue items chosen ≤ 2 * (densityHalf items capacity).value := by
  have hfrac := totalValue_le_fracValue_fracGreedy (K := ℚ) items hpos capacity h
  have hfill := fracValue_fracFill_le_add (K := ℚ) items (densityOrder items capacity)
    (nodup_densityOrder items capacity) capacity
    (totalValue items (bestSingleton items capacity)) fun j hj =>
      value_le_bestSingleton items capacity ((mem_densityOrder items capacity j).mp hj)
  have hsum : totalValue items chosen ≤
      totalValue items (greedyPrefix items capacity) +
        totalValue items (bestSingleton items capacity) := by
    have : (totalValue items chosen : ℚ) ≤
        (totalValue items (greedyPrefix items capacity) : ℚ) +
          (totalValue items (bestSingleton items capacity) : ℚ) :=
      hfrac.trans hfill
    exact_mod_cast this
  rw [densityHalf_value_eq_max]
  omega

/-- **Comparison with the exact optimum.** The optimum value computed by the verified dynamic
program `solve` is at most twice the value returned by `densityHalf`. -/
theorem solve_value_le_two_mul_densityHalf (hpos : ∀ x ∈ items, 0 < x.weight) (capacity : Nat) :
    (solve items capacity).ret.value ≤ 2 * (densityHalf items capacity).value := by
  obtain ⟨hfeas, hval, -⟩ := solve_correct items capacity
  rw [hval]
  exact densityHalf_approx items hpos capacity hfeas

/-- **The returned value is at most the optimum.** -/
theorem densityHalf_value_le_solve (capacity : Nat) :
    (densityHalf items capacity).value ≤ (solve items capacity).ret.value := by
  obtain ⟨-, -, hopt⟩ := solve_correct items capacity
  rw [densityHalf_value]
  exact hopt _ (densityHalf_feasible items capacity)

/-- **The prefix alone has unbounded loss.** For every capacity $W > 2$ and the items
$(1, 2), (W, W)$, the greedy density prefix is the first item, of value $2$, while the second item
alone is feasible and has value $W$. -/
theorem greedyPrefix_loss (W : Nat) (hW : 2 < W) :
    greedyPrefix [⟨1, 2⟩, ⟨W, W⟩] W = {⟨0, by simp⟩} ∧
      totalValue [⟨1, 2⟩, ⟨W, W⟩] (greedyPrefix [⟨1, 2⟩, ⟨W, W⟩] W) = 2 ∧
      Feasible [⟨1, 2⟩, ⟨W, W⟩] W {⟨1, by simp⟩} ∧
      totalValue [⟨1, 2⟩, ⟨W, W⟩] {⟨1, by simp⟩} = W := by
  have h1 : (1 : Nat) ≤ W := by omega
  have hord : densityOrder [⟨1, 2⟩, ⟨W, W⟩] W = [⟨0, by simp⟩, ⟨1, by simp⟩] := by
    have h2 : W ≤ 2 * W := by omega
    simp [densityOrder, fittingPositions, List.finRange_succ, h1, densitySort, densityInsert,
      DensityGE, h2]
  have hpre : greedyPrefix [⟨1, 2⟩, ⟨W, W⟩] W = {⟨0, by simp⟩} := by
    have h2 : ¬ W ≤ W - 1 := by omega
    rw [greedyPrefix, hord]
    simp [densityPrefix, h1, h2]
  refine ⟨hpre, ?_, ?_, ?_⟩
  · rw [hpre]
    simp [totalValue]
  · simp [Feasible, totalWeight]
  · simp [totalValue]

end Cslib.Algorithms.Lean.TimeM.Knapsack
