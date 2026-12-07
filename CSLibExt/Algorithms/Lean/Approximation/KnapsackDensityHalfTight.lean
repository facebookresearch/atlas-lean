/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.KnapsackDensityHalf
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The factor two of the density half-approximation is tight

`densityHalf` (in `CSLibExt.Algorithms.Lean.Approximation.KnapsackDensityHalf`) returns the
better of the greedy density prefix and the best feasible singleton. If every item has positive
weight, twice the returned value bounds every feasible value (`densityHalf_approx`). This module
shows that no better factor holds for this rule.

For `n ≥ 1`, capacity `2n` and the items `(n + 1, n + 1), (n, n), (n, n)` (weight, value) in this
order (`tightItems`), every density is `1`, so the density order is the index order. The prefix
takes the first item and stops, because `2n - (n + 1) < n`, and the best singleton is the same
item, so the rule returns `n + 1` (`densityHalf_tightItems`). The two items of weight `n` fill the
knapsack, and since every value equals its weight no feasible set is worth more than the
capacity, so the optimum computed by `solve` is `2n` (`solve_tightItems`). At `n = 1` the two
values coincide; for `n ≥ 2` the rule loses.

* `tendsto_densityHalf_div_solve_tightItems`: the ratio `(n + 1) / (2n)` of the returned value to
  the optimum tends to `1 / 2`.
* `densityHalf_no_better_factor`: for every `α > 1/2` in an Archimedean ordered field there is
  an instance with positive weights on which the returned value is below `α` times the optimum.

The prefix alone is weaker. On the items `(1, 2), (W, W)` with capacity `W > 2` it is worth `2`
while the optimum is at least `W` (`greedyPrefix_loss`), so for `W ≥ 5` twice the prefix is below
the optimum (`two_mul_greedyPrefix_lt_solve`); the test module pins `W = 3, 4`, where twice the
prefix still reaches the optimum, against `W = 5`.

## References

* T. Roughgarden, *CS364A: Algorithmic Game Theory*, Lecture 4, Stanford University, Fall 2013,
  Section 2.2, Theorem 2.1.
* D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
  University Press, 2011, Exercise 3.1.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.TimeM.Knapsack

/-- **Value at most the capacity.** If every item has value equal to its weight, every feasible
set has total value at most the capacity. -/
theorem totalValue_le_of_value_eq_weight (items : List Item)
    (h : ∀ x ∈ items, x.value = x.weight) {capacity : Nat}
    {chosen : Finset (Fin items.length)} (hchosen : Feasible items capacity chosen) :
    totalValue items chosen ≤ capacity := by
  have hvw : totalValue items chosen = totalWeight items chosen :=
    Finset.sum_congr rfl fun i _ => h _ (List.get_mem items i)
  rw [hvw]
  exact hchosen

/-- **The tight family.** The items $(n + 1, n + 1), (n, n), (n, n)$. For $n ≥ 1$ they all have
density $1$. -/
def tightItems (n : Nat) : List Item := [⟨n + 1, n + 1⟩, ⟨n, n⟩, ⟨n, n⟩]

/-- For `n ≥ 1`, every item in `tightItems n` has strictly positive weight. -/
theorem tightItems_pos {n : Nat} (hn : 1 ≤ n) : ∀ x ∈ tightItems n, 0 < x.weight := by
  simp only [tightItems, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl) <;> simp <;> omega

/-- **The rule on the tight family.** For $n \ge 1$ and capacity $2n$, the greedy density prefix
and the best feasible singleton are both the first item, so `densityHalf` returns it, with value
$n + 1$. -/
theorem densityHalf_tightItems {n : Nat} (hn : 1 ≤ n) :
    greedyPrefix (tightItems n) (2 * n) = {⟨0, by simp [tightItems]⟩} ∧
      bestSingleton (tightItems n) (2 * n) = {⟨0, by simp [tightItems]⟩} ∧
      (densityHalf (tightItems n) (2 * n)).chosen = {⟨0, by simp [tightItems]⟩} ∧
      (densityHalf (tightItems n) (2 * n)).value = n + 1 := by
  have h1 : n + 1 ≤ 2 * n := by omega
  have h2 : n ≤ 2 * n := by omega
  have h3 : ¬ n ≤ 2 * n - (n + 1) := by omega
  have hfit : fittingPositions (tightItems n) (2 * n) =
      [⟨0, by simp [tightItems]⟩, ⟨1, by simp [tightItems]⟩, ⟨2, by simp [tightItems]⟩] := by
    simp [fittingPositions, tightItems, List.finRange_succ, h1, h2]
  have hord : densityOrder (tightItems n) (2 * n) =
      [⟨0, by simp [tightItems]⟩, ⟨1, by simp [tightItems]⟩, ⟨2, by simp [tightItems]⟩] := by
    rw [densityOrder, hfit]
    simp only [List.insertionSort_cons, List.insertionSort_nil, List.orderedInsert_nil,
      List.orderedInsert_cons]
    simp [DensityGE, tightItems, Nat.mul_comm]
  have hpre : greedyPrefix (tightItems n) (2 * n) = {⟨0, by simp [tightItems]⟩} := by
    rw [greedyPrefix, hord]
    simp only [densityPrefix, tightItems, List.get_eq_getElem, List.getElem_cons_zero,
      List.getElem_cons_succ, h1, h3, ite_true, ite_false]
    rfl
  have hbest : bestSingleton (tightItems n) (2 * n) = {⟨0, by simp [tightItems]⟩} := by
    rw [bestSingleton, hfit]
    simp [List.argmax_cons, tightItems]
  have hval : totalValue (tightItems n) {⟨0, by simp [tightItems]⟩} = n + 1 := by
    rw [totalValue, Finset.sum_singleton]
    rfl
  have hhalf : densityHalf (tightItems n) (2 * n) =
      ⟨{⟨0, by simp [tightItems]⟩}, n + 1⟩ := by
    rw [densityHalf, hpre, hbest, hval]
    simp
  exact ⟨hpre, hbest, by rw [hhalf], by rw [hhalf]⟩

/-- **The optimum on the tight family.** For capacity $2n$, the optimum value computed by `solve`
is $2n$: the two items of weight $n$ fill the knapsack, and no feasible set is worth more than the
capacity because every value equals its weight. -/
theorem solve_tightItems (n : Nat) : (solve (tightItems n) (2 * n)).ret.value = 2 * n := by
  obtain ⟨hfeas, hval, hopt⟩ := solve_correct (tightItems n) (2 * n)
  have hvw : ∀ x ∈ tightItems n, x.value = x.weight := by
    simp [tightItems]
  have hpair : Feasible (tightItems n) (2 * n)
      {⟨1, by simp [tightItems]⟩, ⟨2, by simp [tightItems]⟩} := by
    rw [Feasible, totalWeight, Finset.sum_pair (by simp [Fin.ext_iff])]
    change n + n ≤ 2 * n
    omega
  have hpairval : totalValue (tightItems n)
      {⟨1, by simp [tightItems]⟩, ⟨2, by simp [tightItems]⟩} = 2 * n := by
    rw [totalValue, Finset.sum_pair (by simp [Fin.ext_iff])]
    change n + n = 2 * n
    omega
  refine le_antisymm ?_ ?_
  · rw [hval]
    exact totalValue_le_of_value_eq_weight _ hvw hfeas
  · have h := hopt _ hpair
    rw [hpairval] at h
    exact h

/-- **The ratio tends to one half.** On the tight family the ratio of the value returned by
`densityHalf` to the optimum, $(n + 1) / (2n)$, tends to $1/2$. -/
theorem tendsto_densityHalf_div_solve_tightItems :
    Filter.Tendsto
      (fun n : Nat => ((densityHalf (tightItems n) (2 * n)).value : ℝ) /
        (solve (tightItems n) (2 * n)).ret.value)
      Filter.atTop (nhds (1 / 2)) := by
  have hlim : Filter.Tendsto (fun n : Nat => (1 / 2 : ℝ) + (1 / 2) / (n : ℝ)) Filter.atTop
      (nhds (1 / 2)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ))
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [(densityHalf_tightItems hn).2.2.2, solve_tightItems]
  have hn' : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  push_cast
  field_simp

/-- **No better factor.** For every $\alpha > 1/2$ in an Archimedean ordered field there are
knapsack items with positive weights and a capacity on which the value returned by `densityHalf`
is less than $\alpha$ times the optimum value computed by `solve`. -/
theorem densityHalf_no_better_factor {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] (α : K) (hα : 1 / 2 < α) :
    ∃ items : List Item, ∃ capacity : Nat, (∀ x ∈ items, 0 < x.weight) ∧
      ((densityHalf items capacity).value : K) < α * (solve items capacity).ret.value := by
  have hpos : (0 : K) < 2 * α - 1 := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * α - 1))
  have hn0 : (0 : K) < n := lt_trans (by positivity) hn
  have hn1 : 1 ≤ n := by exact_mod_cast hn0
  refine ⟨tightItems n, 2 * n, tightItems_pos hn1, ?_⟩
  rw [(densityHalf_tightItems hn1).2.2.2, solve_tightItems]
  have hkey : (1 : K) < n * (2 * α - 1) := by
    rwa [div_lt_iff₀ hpos] at hn
  push_cast
  linarith

/-- **The prefix alone is not a half-approximation.** For every capacity $W \ge 5$ and the items
$(1, 2), (W, W)$, twice the value of the greedy density prefix is less than the optimum value
computed by `solve`. -/
theorem two_mul_greedyPrefix_lt_solve (W : Nat) (hW : 5 ≤ W) :
    2 * totalValue [⟨1, 2⟩, ⟨W, W⟩] (greedyPrefix [⟨1, 2⟩, ⟨W, W⟩] W) <
      (solve [⟨1, 2⟩, ⟨W, W⟩] W).ret.value := by
  obtain ⟨-, hpre, hfeas, hval⟩ := greedyPrefix_loss W (by omega)
  have hopt := (solve_correct [⟨1, 2⟩, ⟨W, W⟩] W).2.2 _ hfeas
  omega

end Cslib.Algorithms.Lean.TimeM.Knapsack
