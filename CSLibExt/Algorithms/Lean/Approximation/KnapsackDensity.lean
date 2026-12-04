/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.Knapsack
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Rat.Cast.CharZero

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fractional knapsack by decreasing density

For the items `xᵢ = (wᵢ, vᵢ)` of `CSLibExt.Algorithms.Lean.DynamicProgramming.Knapsack`, with
natural weights and values, and a capacity `W`, a *fractional selection* is a vector
`x : Fin n → K` over an ordered field `K` (such as `ℚ` or `ℝ`) with `0 ≤ xᵢ ≤ 1` and
`∑ xᵢ wᵢ ≤ W` (`FracFeasible`); its value is `∑ xᵢ vᵢ` (`fracValue`).

The greedy algorithm (`fracGreedy`) discards the items heavier than `W` (`fittingPositions`),
sorts the remaining positions by decreasing density `vᵢ / wᵢ` (`densityOrder`; densities are
compared by cross-multiplication, `DensityGE`, and the insertion sort `densitySort` keeps equal
densities in index order), and fills the knapsack along that order (`fracFill`): each item that
still fits is taken whole, the first item that does not fit is taken with the fraction of the
remaining capacity that it can use, and nothing after it is taken.

Main results:

* `fracFill_optimal`: for every nodup order of positions that is sorted by decreasing density,
  the fill is optimal among the fractional selections supported on that order. The proof is a
  density-threshold (dual) certificate `λ ≥ 0`: every term `(vⱼ - λ wⱼ) (yⱼ - xⱼ)` is
  nonpositive, and `λ = 0` or the fill uses the whole capacity. It holds for arbitrary weights.
* `fracGreedy_feasible` and `fracGreedy_optimal`: with positive weights, the greedy vector is a
  fractional selection, and no fractional selection that is zero on the discarded items has a
  larger value. `fracGreedy_optimal_of_forall_le` drops that support condition when no item is
  heavier than `W`.
* `fracFeasible_selectionVector`, `fracValue_selectionVector` and
  `totalValue_le_fracValue_fracGreedy`: the zero-one selection vector of a `Feasible` set is a
  fractional selection that is zero on the discarded items, so the greedy fractional value bounds
  the value of every feasible set.
* `ratCast_fracFill` and `fracValue_fracGreedy_ratCast`: the fill commutes with the cast from `ℚ`,
  so a value computed exactly over `ℚ` is also the value over `ℝ`.

Positive weights make `DensityGE` transitive, which the sort needs. The support condition cannot
be dropped (an overweight item can carry fractional value), and neither can positivity (a
zero-weight, zero-value item compares as equal to every item and breaks the order); both
counterexamples are in the test module.

## References

* T. Roughgarden, *CS364A: Algorithmic Game Theory*, Lecture 4, Stanford University, Fall 2013,
  Section 2, proof of Theorem 2.1 (the greedy fractional solution and its optimality).
* D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
  University Press, 2011, Exercise 3.1.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.TimeM.Knapsack

variable (items : List Item)

/-- **Density comparison.** For knapsack items $x_i = (w_i, v_i)$ and $x_j = (w_j, v_j)$,
position $i$ has density at least that of position $j$ when $v_j w_i \le v_i w_j$, which for
positive weights is $v_i / w_i \ge v_j / w_j$. -/
def DensityGE (i j : Fin items.length) : Prop :=
  (items.get j).value * (items.get i).weight ≤ (items.get i).value * (items.get j).weight

instance : DecidableRel (DensityGE items) := fun _ _ => Nat.decLe _ _

/-- **Fitting positions.** For knapsack items $x_0, \dots, x_{n-1}$ and a capacity $W$, the
retained positions are the indices $i$ with $w_i \le W$, in increasing order; items heavier than
$W$ are discarded. -/
def fittingPositions (capacity : Nat) : List (Fin items.length) :=
  (List.finRange items.length).filter fun i => (items.get i).weight ≤ capacity

/-- **Density insertion.** Insert position $i$ before the first position of a list whose density
is at most that of $i$. -/
def densityInsert (i : Fin items.length) : List (Fin items.length) → List (Fin items.length)
  | [] => [i]
  | j :: l => if DensityGE items i j then i :: j :: l else j :: densityInsert i l

/-- **Density insertion sort.** Insertion sort by decreasing density; it agrees with
`List.insertionSort (DensityGE items)` (`densitySort_eq_insertionSort`), so positions of equal
density keep their order in the input list. -/
def densitySort : List (Fin items.length) → List (Fin items.length)
  | [] => []
  | i :: l => densityInsert items i (densitySort l)

/-- **Density order.** The retained positions sorted by decreasing density; positions of equal
density keep their index order. -/
def densityOrder (capacity : Nat) : List (Fin items.length) :=
  densitySort items (fittingPositions items capacity)

/-- **Density insertion is ordered insertion.** -/
theorem densityInsert_eq_orderedInsert (i : Fin items.length) (l : List (Fin items.length)) :
    densityInsert items i l = l.orderedInsert (DensityGE items) i := by
  induction l with
  | nil => simp [densityInsert]
  | cons j l ih =>
      simp only [densityInsert, List.orderedInsert_cons, ih]

/-- **Density sort is insertion sort.** -/
theorem densitySort_eq_insertionSort (l : List (Fin items.length)) :
    densitySort items l = l.insertionSort (DensityGE items) := by
  induction l with
  | nil => simp [densitySort]
  | cons i l ih =>
      simp only [densitySort, List.insertionSort_cons, ih, densityInsert_eq_orderedInsert]

/-- **Fractional fill along an order.** For an order $o$ of positions and a remaining capacity
$c$, the fill takes the head $i$ of $o$ whole and continues with capacity $c - w_i$ if
$w_i \le c$; otherwise it takes the fraction $c / w_i$ of $i$ and stops. The result is the
vector of fractions, zero on every position the fill does not reach. -/
def fracFill (K : Type*) [Field K] : List (Fin items.length) → Nat → Fin items.length → K
  | [], _, _ => 0
  | i :: rest, c, j =>
      if (items.get i).weight ≤ c then
        if j = i then 1 else fracFill K rest (c - (items.get i).weight) j
      else if j = i then (c : K) / (items.get i).weight else 0

/-- **Fractional value.** The value $\sum_j x_j v_j$ of a vector $x$ of fractions. -/
def fracValue {K : Type*} [Field K] (x : Fin items.length → K) : K :=
  ∑ j, x j * (items.get j).value

/-- **Fractional weight.** The weight $\sum_j x_j w_j$ of a vector $x$ of fractions. -/
def fracWeight {K : Type*} [Field K] (x : Fin items.length → K) : K :=
  ∑ j, x j * (items.get j).weight

/-- **Fractional selection.** A vector $x$ is a fractional selection for capacity $W$ when
$0 \le x_j \le 1$ for every position $j$ and $\sum_j x_j w_j \le W$. -/
def FracFeasible {K : Type*} [Field K] [LinearOrder K] (capacity : Nat)
    (x : Fin items.length → K) : Prop :=
  (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧ fracWeight items x ≤ capacity

instance {K : Type*} [Field K] [LinearOrder K] (capacity : Nat) (x : Fin items.length → K) :
    Decidable (FracFeasible items capacity x) := by
  unfold FracFeasible
  infer_instance

/-- **Greedy fractional knapsack.** The fractional fill of capacity $W$ along the density order of
the retained positions. -/
def fracGreedy (K : Type*) [Field K] (capacity : Nat) : Fin items.length → K :=
  fracFill items K (densityOrder items capacity) capacity

/-- **Selection vector.** The zero-one vector of a set $S$ of positions: $x_j = 1$ for $j \in S$
and $x_j = 0$ otherwise. -/
def selectionVector (K : Type*) [Field K] (chosen : Finset (Fin items.length)) :
    Fin items.length → K :=
  fun j => if j ∈ chosen then 1 else 0

section Field

variable {K : Type*} [Field K]

private theorem sum_ite_eq_add (i : Fin items.length) (a : K) (f u : Fin items.length → K)
    (hf : f i = 0) :
    ∑ j, (if j = i then a else f j) * u j = a * u i + ∑ j, f j * u j := by
  have h : ∀ j, (if j = i then a else f j) * u j =
      (if j = i then a * u i else 0) + f j * u j := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp [hf]
    · simp [hj]
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- **The fill vanishes off its order.** -/
theorem fracFill_eq_zero_of_notMem (ord : List (Fin items.length)) (c : Nat)
    {j : Fin items.length} (hj : j ∉ ord) : fracFill items K ord c j = 0 := by
  induction ord generalizing c with
  | nil => rfl
  | cons i rest ih =>
      have hji : j ≠ i := fun h => hj (h ▸ List.mem_cons_self)
      have hjr : j ∉ rest := fun h => hj (List.mem_cons_of_mem i h)
      simp only [fracFill, hji, ite_false]
      split_ifs
      · exact ih _ hjr
      · rfl

/-- **Weight of a fill step.** If $i$ does not occur later in the order, taking $i$ whole adds
$w_i$ to the weight of the rest of the fill. -/
theorem fracWeight_fracFill_cons_of_le (i : Fin items.length)
    (rest : List (Fin items.length)) (c : Nat) (hi : i ∉ rest)
    (hw : (items.get i).weight ≤ c) :
    fracWeight items (fracFill items K (i :: rest) c) = (items.get i).weight +
      fracWeight items (fracFill items K rest (c - (items.get i).weight)) := by
  unfold fracWeight
  simp only [fracFill, hw, ite_true]
  rw [sum_ite_eq_add items i 1 _ _ (fracFill_eq_zero_of_notMem items rest _ hi), one_mul]

/-- **Value of a fill step.** If $i$ does not occur later in the order, taking $i$ whole adds
$v_i$ to the value of the rest of the fill. -/
theorem fracValue_fracFill_cons_of_le (i : Fin items.length)
    (rest : List (Fin items.length)) (c : Nat) (hi : i ∉ rest)
    (hw : (items.get i).weight ≤ c) :
    fracValue items (fracFill items K (i :: rest) c) = (items.get i).value +
      fracValue items (fracFill items K rest (c - (items.get i).weight)) := by
  unfold fracValue
  simp only [fracFill, hw, ite_true]
  rw [sum_ite_eq_add items i 1 _ _ (fracFill_eq_zero_of_notMem items rest _ hi), one_mul]

/-- **The fractional step ends the fill.** -/
theorem fracFill_cons_of_lt (i : Fin items.length) (rest : List (Fin items.length))
    (c : Nat) (hw : ¬ (items.get i).weight ≤ c) :
    fracFill items K (i :: rest) c =
      fun j => if j = i then (c : K) / (items.get i).weight else 0 := by
  funext j
  simp only [fracFill, hw, ite_false]

private theorem sum_ite_single (i : Fin items.length) (a : K) (u : Fin items.length → K) :
    ∑ j, (if j = i then a else 0) * u j = a * u i := by
  simp

/-- **Value of the fractional step.** If $w_i > c$, the fill of $c$ along $i :: o$ has value
$(c / w_i) \, v_i$. -/
theorem fracValue_fracFill_cons_of_lt (i : Fin items.length) (rest : List (Fin items.length))
    (c : Nat) (hw : ¬ (items.get i).weight ≤ c) :
    fracValue items (fracFill items K (i :: rest) c) =
      (c : K) / (items.get i).weight * (items.get i).value := by
  rw [fracFill_cons_of_lt items i rest c hw, fracValue, sum_ite_single]

/-- **Value of a selection vector.** The fractional value of the selection vector of $S$ is the
total value of $S$. -/
theorem fracValue_selectionVector (chosen : Finset (Fin items.length)) :
    fracValue items (selectionVector items K chosen) = totalValue items chosen := by
  simp [fracValue, selectionVector, totalValue, ite_mul, Finset.sum_ite_mem]

/-- **Weight of a selection vector.** The fractional weight of the selection vector of $S$ is the
total weight
of $S$. -/
theorem fracWeight_selectionVector (chosen : Finset (Fin items.length)) :
    fracWeight items (selectionVector items K chosen) = totalWeight items chosen := by
  simp [fracWeight, selectionVector, totalWeight, ite_mul, Finset.sum_ite_mem]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- **Fill fractions lie in the unit interval.** -/
theorem fracFill_mem_unit (ord : List (Fin items.length)) (c : Nat) (j : Fin items.length) :
    0 ≤ fracFill items K ord c j ∧ fracFill items K ord c j ≤ 1 := by
  induction ord generalizing c with
  | nil => simp [fracFill]
  | cons i rest ih =>
      simp only [fracFill]
      split_ifs with hw hji hji
      · simp
      · exact ih _
      · have hc : (c : K) < (items.get i).weight := by exact_mod_cast Nat.lt_of_not_le hw
        have hpos : (0 : K) < (items.get i).weight := lt_of_le_of_lt (Nat.cast_nonneg c) hc
        exact ⟨div_nonneg (Nat.cast_nonneg c) hpos.le, (div_le_one hpos).mpr hc.le⟩
      · simp

/-- **The fill respects the capacity.** -/
theorem fracWeight_fracFill_le (ord : List (Fin items.length)) (hnd : ord.Nodup) (c : Nat) :
    fracWeight items (fracFill items K ord c) ≤ c := by
  induction ord generalizing c with
  | nil => simp [fracWeight, fracFill]
  | cons i rest ih =>
      rw [List.nodup_cons] at hnd
      by_cases hw : (items.get i).weight ≤ c
      · rw [fracWeight_fracFill_cons_of_le items i rest c hnd.1 hw]
        have h := ih hnd.2 (c - (items.get i).weight)
        rw [Nat.cast_sub hw] at h
        linarith
      · rw [fracFill_cons_of_lt items i rest c hw, fracWeight, sum_ite_single]
        have hpos : (0 : K) < (items.get i).weight := by
          exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le c) (Nat.lt_of_not_le hw)
        rw [div_mul_cancel₀ _ hpos.ne']

/-- **The fill is a fractional selection.** -/
theorem fracFill_feasible (ord : List (Fin items.length)) (hnd : ord.Nodup) (c : Nat) :
    FracFeasible items c (fracFill items K ord c) :=
  ⟨fun j => fracFill_mem_unit items ord c j, fracWeight_fracFill_le items ord hnd c⟩

/-- The density-threshold certificate of a sorted fill. -/
private theorem fracFill_certificate (ord : List (Fin items.length)) (hnd : ord.Nodup)
    (hpw : ord.Pairwise (DensityGE items)) (c : Nat) :
    ∃ lam : K, 0 ≤ lam ∧
      (lam = 0 ∨ ∃ r ∈ ord, (0 : K) < (items.get r).weight ∧
        lam * (items.get r).weight = (items.get r).value) ∧
      (lam = 0 ∨ fracWeight items (fracFill items K ord c) = c) ∧
      ∀ j ∈ ord, ∀ y : K, 0 ≤ y → y ≤ 1 →
        (((items.get j).value : K) - lam * (items.get j).weight) *
          (y - fracFill items K ord c j) ≤ 0 := by
  induction ord generalizing c with
  | nil => exact ⟨0, le_rfl, Or.inl rfl, Or.inl rfl, by simp⟩
  | cons i rest ih =>
      rw [List.nodup_cons] at hnd
      rw [List.pairwise_cons] at hpw
      by_cases hw : (items.get i).weight ≤ c
      · obtain ⟨lam, hlam, hr, hfull, hsign⟩ := ih hnd.2 hpw.2 (c - (items.get i).weight)
        refine ⟨lam, hlam, ?_, ?_, ?_⟩
        · rcases hr with hr | ⟨r, hr, hrpos, hrlam⟩
          · exact Or.inl hr
          · exact Or.inr ⟨r, List.mem_cons_of_mem i hr, hrpos, hrlam⟩
        · rcases hfull with hfull | hfull
          · exact Or.inl hfull
          · right
            rw [fracWeight_fracFill_cons_of_le items i rest c hnd.1 hw, hfull, Nat.cast_sub hw]
            ring
        · intro j hj y hy0 hy1
          rcases List.mem_cons.mp hj with rfl | hj
          · simp only [fracFill, hw, ite_true]
            have hv : lam * (items.get j).weight ≤ (items.get j).value := by
              rcases hr with hr | ⟨r, hr, hrpos, hrlam⟩
              · rw [hr, zero_mul]
                exact Nat.cast_nonneg _
              · have hd : ((items.get r).value : K) * (items.get j).weight ≤
                    (items.get j).value * (items.get r).weight := by
                  exact_mod_cast hpw.1 r hr
                rw [← hrlam] at hd
                refine le_of_mul_le_mul_right ?_ hrpos
                linarith
            nlinarith
          · have hji : j ≠ i := fun h => hnd.1 (h ▸ hj)
            have := hsign j hj y hy0 hy1
            simpa only [fracFill, hw, hji, ite_true, ite_false] using this
      · have hpos : (0 : K) < (items.get i).weight := by
          exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le c) (Nat.lt_of_not_le hw)
        refine ⟨(items.get i).value / (items.get i).weight,
          div_nonneg (Nat.cast_nonneg _) hpos.le,
          Or.inr ⟨i, List.mem_cons_self, hpos, div_mul_cancel₀ _ hpos.ne'⟩, Or.inr ?_, ?_⟩
        · rw [fracFill_cons_of_lt items i rest c hw, fracWeight, sum_ite_single,
            div_mul_cancel₀ _ hpos.ne']
        · intro j hj y hy0 _
          rw [fracFill_cons_of_lt items i rest c hw]
          rcases List.mem_cons.mp hj with rfl | hj
          · rw [div_mul_cancel₀ _ hpos.ne', sub_self, zero_mul]
          · have hji : j ≠ i := fun h => hnd.1 (h ▸ hj)
            simp only [hji, ite_false, sub_zero]
            have hd : ((items.get j).value : K) * (items.get i).weight ≤
                (items.get i).value * (items.get j).weight := by
              exact_mod_cast hpw.1 j hj
            have hle : ((items.get j).value : K) -
                (items.get i).value / (items.get i).weight * (items.get j).weight ≤ 0 := by
              rw [sub_nonpos, div_mul_eq_mul_div, le_div_iff₀ hpos]
              exact hd
            exact mul_nonpos_of_nonpos_of_nonneg hle hy0

/-- **Optimality of a density-sorted fill.** Let $o$ be a duplicate-free list of positions sorted
by decreasing density, and let $c$ be a capacity. Every fractional selection $y$ for $c$ that is
zero off $o$ satisfies $\sum_j y_j v_j \le \sum_j x_j v_j$ for the fill $x$ of $c$ along $o$. No
condition on the weights is needed. -/
theorem fracFill_optimal (ord : List (Fin items.length)) (hnd : ord.Nodup)
    (hpw : ord.Pairwise (DensityGE items)) (c : Nat) (y : Fin items.length → K)
    (hy : FracFeasible items c y) (hsupp : ∀ j, j ∉ ord → y j = 0) :
    fracValue items y ≤ fracValue items (fracFill items K ord c) := by
  obtain ⟨lam, hlam, -, hfull, hsign⟩ := fracFill_certificate (K := K) items ord hnd hpw c
  set x := fracFill items K ord c with hx
  have key : fracValue items y - fracValue items x =
      (∑ j, (((items.get j).value : K) - lam * (items.get j).weight) * (y j - x j)) +
        lam * (fracWeight items y - fracWeight items x) := by
    simp only [fracValue, fracWeight, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hterm : (∑ j, (((items.get j).value : K) - lam * (items.get j).weight) * (y j - x j))
      ≤ 0 := by
    refine Finset.sum_nonpos fun j _ => ?_
    by_cases hj : j ∈ ord
    · exact hsign j hj (y j) (hy.1 j).1 (hy.1 j).2
    · rw [hsupp j hj, hx, fracFill_eq_zero_of_notMem items ord c hj, sub_zero, mul_zero]
  have hcap : lam * (fracWeight items y - fracWeight items x) ≤ 0 := by
    rcases hfull with h | h
    · rw [h, zero_mul]
    · rw [h]
      exact mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hy.2)
  linarith

/-- **Positivity makes the density comparison transitive.** -/
theorem densityGE_trans (hpos : ∀ x ∈ items, 0 < x.weight) {a b c : Fin items.length}
    (hab : DensityGE items a b) (hbc : DensityGE items b c) : DensityGE items a c := by
  unfold DensityGE at *
  have hb : 0 < (items.get b).weight := hpos _ (List.get_mem items b)
  refine Nat.le_of_mul_le_mul_right ?_ hb
  calc (items.get c).value * (items.get a).weight * (items.get b).weight
      = (items.get c).value * (items.get b).weight * (items.get a).weight := by ring
    _ ≤ (items.get b).value * (items.get c).weight * (items.get a).weight :=
        Nat.mul_le_mul_right _ hbc
    _ = (items.get b).value * (items.get a).weight * (items.get c).weight := by ring
    _ ≤ (items.get a).value * (items.get b).weight * (items.get c).weight :=
        Nat.mul_le_mul_right _ hab
    _ = (items.get a).value * (items.get c).weight * (items.get b).weight := by ring

/-- **Membership in the density order.** A position occurs in the density order for $W$ exactly
when its item weighs at most $W$. -/
theorem mem_densityOrder (capacity : Nat) (j : Fin items.length) :
    j ∈ densityOrder items capacity ↔ (items.get j).weight ≤ capacity := by
  rw [densityOrder, densitySort_eq_insertionSort, (List.perm_insertionSort _ _).mem_iff,
    fittingPositions,     List.mem_filter]
  simp

/-- **The density order has no duplicates.** -/
theorem nodup_densityOrder (capacity : Nat) : (densityOrder items capacity).Nodup := by
  rw [densityOrder, densitySort_eq_insertionSort]
  exact (List.perm_insertionSort _ _).nodup_iff.mpr ((List.nodup_finRange _).filter _)

/-- **The density order is sorted.** With positive weights, every position of the density order
has density at least that of every later position. -/
theorem pairwise_densityOrder (hpos : ∀ x ∈ items, 0 < x.weight) (capacity : Nat) :
    (densityOrder items capacity).Pairwise (DensityGE items) := by
  have : Std.Total (DensityGE items) := ⟨fun _ _ => Nat.le_total _ _⟩
  have : IsTrans (Fin items.length) (DensityGE items) :=
    ⟨fun _ _ _ hab hbc => densityGE_trans items hpos hab hbc⟩
  rw [densityOrder, densitySort_eq_insertionSort]
  exact List.pairwise_insertionSort _ _

/-- **The greedy vector is a fractional selection.** -/
theorem fracGreedy_feasible (capacity : Nat) :
    FracFeasible items capacity (fracGreedy items K capacity) :=
  fracFill_feasible items _ (nodup_densityOrder items capacity) capacity

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The greedy vector is zero on discarded items.** -/
theorem fracGreedy_eq_zero_of_lt (capacity : Nat) {j : Fin items.length}
    (hj : capacity < (items.get j).weight) : fracGreedy items K capacity j = 0 :=
  fracFill_eq_zero_of_notMem items _ capacity
    fun h => absurd ((mem_densityOrder items capacity j).mp h) (Nat.not_le.mpr hj)

/-- **Optimality of greedy fractional knapsack.** For knapsack items with positive weights and a
capacity $W$, every fractional selection $y$ for $W$ with $y_j = 0$ whenever $w_j > W$ has
value at most that of the greedy vector. -/
theorem fracGreedy_optimal (hpos : ∀ x ∈ items, 0 < x.weight) (capacity : Nat)
    (y : Fin items.length → K) (hy : FracFeasible items capacity y)
    (hover : ∀ j, capacity < (items.get j).weight → y j = 0) :
    fracValue items y ≤ fracValue items (fracGreedy items K capacity) :=
  fracFill_optimal items _ (nodup_densityOrder items capacity)
    (pairwise_densityOrder items hpos capacity) capacity y hy fun j hj =>
      hover j (Nat.lt_of_not_le fun h => hj ((mem_densityOrder items capacity j).mpr h))

/-- **Optimality without discarded items.** If no item weighs more than $W$, the greedy vector is
optimal among all fractional selections for $W$. -/
theorem fracGreedy_optimal_of_forall_le (hpos : ∀ x ∈ items, 0 < x.weight) (capacity : Nat)
    (hle : ∀ x ∈ items, x.weight ≤ capacity) (y : Fin items.length → K)
    (hy : FracFeasible items capacity y) :
    fracValue items y ≤ fracValue items (fracGreedy items K capacity) :=
  fracGreedy_optimal items hpos capacity y hy fun j hj =>
    absurd (hle _ (List.get_mem items j)) (Nat.not_le.mpr hj)

/-- **Zero-one selections are fractional selections.** The selection vector of a feasible set is a
fractional selection for the same capacity. -/
theorem fracFeasible_selectionVector {capacity : Nat} {chosen : Finset (Fin items.length)}
    (h : Feasible items capacity chosen) :
    FracFeasible items capacity (selectionVector items K chosen) := by
  refine ⟨fun j => ?_, ?_⟩
  · unfold selectionVector
    split_ifs <;> simp
  · rw [fracWeight_selectionVector]
    exact_mod_cast h

/-- **Feasible sets contain no discarded item.** -/
theorem weight_le_of_mem_feasible {capacity : Nat} {chosen : Finset (Fin items.length)}
    (h : Feasible items capacity chosen) {j : Fin items.length} (hj : j ∈ chosen) :
    (items.get j).weight ≤ capacity :=
  (Finset.single_le_sum (f := fun i => (items.get i).weight) (fun _ _ => Nat.zero_le _) hj).trans h

/-- **The greedy fractional value bounds every feasible set.** For knapsack items with positive
weights and a capacity $W$, every feasible set of items has total value at most the value of the
greedy fractional vector. -/
theorem totalValue_le_fracValue_fracGreedy (hpos : ∀ x ∈ items, 0 < x.weight) (capacity : Nat)
    {chosen : Finset (Fin items.length)} (h : Feasible items capacity chosen) :
    (totalValue items chosen : K) ≤ fracValue items (fracGreedy items K capacity) := by
  rw [← fracValue_selectionVector items chosen]
  refine fracGreedy_optimal items hpos capacity _ (fracFeasible_selectionVector items h)
    fun j hj => ?_
  have hjS : j ∉ chosen := fun hm =>
    absurd (weight_le_of_mem_feasible items h hm) (Nat.not_le.mpr hj)
  simp [selectionVector, hjS]

end Field

section Cast

variable {K : Type*} [Field K] [CharZero K]

/-- **The fill commutes with the cast from `ℚ`.** -/
theorem ratCast_fracFill (ord : List (Fin items.length)) (c : Nat) (j : Fin items.length) :
    ((fracFill items ℚ ord c j : ℚ) : K) = fracFill items K ord c j := by
  induction ord generalizing c with
  | nil => simp [fracFill]
  | cons i rest ih =>
      simp only [fracFill]
      split_ifs
      · exact Rat.cast_one
      · exact ih _
      · rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
      · exact Rat.cast_zero

/-- **Greedy values computed over `ℚ`.** The greedy fractional value over a field of
characteristic zero is the cast of the greedy fractional value over `ℚ`. -/
theorem fracValue_fracGreedy_ratCast (capacity : Nat) :
    fracValue items (fracGreedy items K capacity) =
      ((fracValue items (fracGreedy items ℚ capacity) : ℚ) : K) := by
  unfold fracValue fracGreedy
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Rat.cast_mul, ratCast_fracFill, Rat.cast_natCast]

end Cast

end Cslib.Algorithms.Lean.TimeM.Knapsack
