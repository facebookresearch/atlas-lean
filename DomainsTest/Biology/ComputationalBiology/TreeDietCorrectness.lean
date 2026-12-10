/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TreeDietCorrectness
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases

/-! Tests for the correctness of the tree-diet dynamic program.

The graph is the triangle `⊤` on `Fin 3`, except for `P`. Each value of the dynamic program and
each minimum number of lost edges is computed from the definitions, by `decide +kernel`.

* `P3` is the path `0 → 1 → 2` with bags `∅`, `{0, 1, 2}`, `{1, 2}`, of width `2`. With target `1`
  the dynamic program returns `2`; every `1`-tree-diet loses an edge, and `bP3`, which drops
  vertex `2` at `1` and keeps it at `2`, loses one.
* `W` is the root `0` with bag `∅`, its child `1` with bag `{0, 1, 2}`, and the children `2` and
  `3` of `1` with bags `{0, 1}` and `{0, 2}`. With target `1` the dynamic program returns `2`, not
  `3`: keeping `s(1, 2)` at `1` leaves no room there for vertex `0`, which the rules (R3) and
  (R4) then keep in at most one of the children `2` and `3`. Every `1`-tree-diet loses an edge, and
  `bW`, which drops vertex `1` at `1` and keeps it at `2`, loses one.
* `P` is the path `0 → 1` with bags `∅`, `{0, 1}` on `Fin 2`, with the edge `⊤`: at the root, the
  dynamic program and the table cell are both `1`.
* `S` is the root `0` with bag `∅` and two children with bags `{0, 1, 2}`, whose occurrences are
  not connected: the dynamic program with target `1` returns `2`, counting an edge at each child,
  but every `1`-tree-diet loses two of the three edges.
* `R` is a single node with the bag `{0, 1, 2}`, which is not empty: the dynamic program with
  target `1` returns `0`, but a `1`-tree-diet keeps an edge.
* Emptying every bag of `P3` is a `1`-tree-diet but no solution, and loses all three edges.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.TreeDietCorrectness

open Domains.Biology.ComputationalBiology.TreeDiet RootedBagTree

/-- The path `0 → 1 → 2` with bags `∅`, `{0, 1, 2}`, `{1, 2}`. -/
abbrev P3 : RootedBagTree (Fin 3) where
  n := 2
  parent := ![0, 0, 1]
  parent_zero := rfl
  parent_lt := by decide
  bag := ![∅, {0, 1, 2}, {1, 2}]

/-- The `1`-tree-diet of `P3` keeping `{0, 1}` and `{1, 2}`. -/
def bP3 : Fin 3 → Finset (Fin 3) := ![∅, {0, 1}, {1, 2}]

/-- The root `0` with bag `∅`, its child `1` with bag `{0, 1, 2}`, and the children `2` and `3`
of `1` with bags `{0, 1}` and `{0, 2}`. -/
abbrev W : RootedBagTree (Fin 3) where
  n := 3
  parent := ![0, 0, 1, 1]
  parent_zero := rfl
  parent_lt := by decide
  bag := ![∅, {0, 1, 2}, {0, 1}, {0, 2}]

/-- The `1`-tree-diet of `W` keeping `{0, 2}`, `{0, 1}` and `{0, 2}`. -/
def bW : Fin 4 → Finset (Fin 3) := ![∅, {0, 2}, {0, 1}, {0, 2}]

/-- The path `0 → 1` with bags `∅`, `{0, 1}`. -/
abbrev P : RootedBagTree (Fin 2) where
  n := 1
  parent := ![0, 0]
  parent_zero := rfl
  parent_lt := by decide
  bag := ![∅, {0, 1}]

/-- The root `0` with bag `∅` and children `1` and `2` with bags `{0, 1, 2}`. -/
abbrev S : RootedBagTree (Fin 3) where
  n := 2
  parent := ![0, 0, 0]
  parent_zero := rfl
  parent_lt := by decide
  bag := ![∅, {0, 1, 2}, {0, 1, 2}]

/-- The `1`-tree-diet of `S` keeping `{0, 1}` and `{2}`. -/
def bS : Fin 3 → Finset (Fin 3) := ![∅, {0, 1}, {2}]

/-- The single node with bag `{0, 1, 2}`. -/
abbrev R : RootedBagTree (Fin 3) where
  n := 0
  parent := ![0]
  parent_zero := rfl
  parent_lt := by decide
  bag := ![{0, 1, 2}]

/-- The `1`-tree-diet of `R` keeping `{0, 1}`. -/
def bR : Fin 1 → Finset (Fin 3) := ![{0, 1}]

example : P3.IsConnectedOccurrences ∧ W.IsConnectedOccurrences ∧ P.IsConnectedOccurrences ∧
    R.IsConnectedOccurrences ∧ ¬S.IsConnectedOccurrences := by
  decide +kernel

example : P3.width = 2 ∧ W.width = 2 ∧ S.width = 2 ∧ R.width = 2 := by decide +kernel

/-! ### Worked cases -/

/-- The dynamic program on `P3` with target `1`, computed from its definition. -/
example : P3.dp ⊤ 1 0 (fun _ => .red) = 2 := by decide +kernel

/-- `bP3` is a `1`-tree-diet of `P3` that loses the edge `s(0, 2)` only. -/
example : P3.IsDTreeDiet 1 bP3 ∧ (P3.withBags bP3).lostEdges ⊤ = {s(0, 2)} := by decide +kernel

private theorem solution_P3 : P3.IsTreeDietSolution ⊤ 1 bP3 := by
  refine ⟨by decide +kernel, fun b' hb' => ?_⟩
  have hl : ((P3.withBags bP3).lostEdges ⊤).card = 1 := by decide +kernel
  have key : ∀ b' : Fin 3 → Finset (Fin 3), P3.IsDTreeDiet 1 b' →
      1 ≤ ((P3.withBags b').lostEdges ⊤).card := by
    decide +kernel
  rw [hl]
  exact key b' hb'

/-- The theorem applied to `P3` and its solution `bP3`: the dynamic program returns the three
edges minus the one that `bP3` loses. -/
example : P3.dp ⊤ 1 0 (fun _ => .red) =
    (((⊤ : SimpleGraph (Fin 3)).edgeFinset.card - ((P3.withBags bP3).lostEdges ⊤).card : ℕ) :
      WithBot ℕ) :=
  dp_root_eq_card_sub_card_lostEdges P3 (by decide +kernel) (by decide +kernel) ⊤
    (tw := 2) (by decide +kernel) (by omega) solution_P3

/-- The dynamic program on `W` with target `1`, computed from its definition: `2`, not `3`, as
vertex `0`, when not green at `1`, is kept in at most one of the children `2` and `3`. -/
example : W.dp ⊤ 1 0 (fun _ => .red) = 2 := by decide +kernel

/-- `bW` is a `1`-tree-diet of `W` that loses the edge `s(1, 2)` only. -/
example : W.IsDTreeDiet 1 bW ∧ (W.withBags bW).lostEdges ⊤ = {s(1, 2)} := by decide +kernel

-- Every `1`-tree-diet of `W` loses an edge, checked over all choices of bags inside the bags of
-- `W`, the root bag being empty.
private theorem one_le_card_lostEdges_W :
    ∀ x ∈ (W.bag 1).powerset, ∀ y ∈ (W.bag 2).powerset, ∀ z ∈ (W.bag 3).powerset,
      W.IsDTreeDiet 1 ![∅, x, y, z] → 1 ≤ ((W.withBags ![∅, x, y, z]).lostEdges ⊤).card := by
  decide +kernel

private theorem solution_W : W.IsTreeDietSolution ⊤ 1 bW := by
  refine ⟨by decide +kernel, fun b' hb' => ?_⟩
  have hl : ((W.withBags bW).lostEdges ⊤).card = 1 := by decide +kernel
  have hb'eq : b' = ![∅, b' 1, b' 2, b' 3] := by
    funext i
    fin_cases i
    · exact Finset.subset_empty.1 (hb'.1.1 0)
    all_goals rfl
  rw [hl, hb'eq]
  rw [hb'eq] at hb'
  exact one_le_card_lostEdges_W _ (Finset.mem_powerset.2 (hb'.1.1 1)) _
    (Finset.mem_powerset.2 (hb'.1.1 2)) _ (Finset.mem_powerset.2 (hb'.1.1 3)) hb'

/-- The theorem applied to `W` and its solution `bW`. -/
example : W.dp ⊤ 1 0 (fun _ => .red) =
    (((⊤ : SimpleGraph (Fin 3)).edgeFinset.card - ((W.withBags bW).lostEdges ⊤).card : ℕ) :
      WithBot ℕ) :=
  dp_root_eq_card_sub_card_lostEdges W (by decide +kernel) (by decide +kernel) ⊤
    (tw := 2) (by decide +kernel) (by omega) solution_W

/-- At the root of `P`, the dynamic program and the table cell, each computed from its
definition, are both `1`, as `dp_eq_cell` says. -/
example : P.dp ⊤ 1 0 (fun _ => .red) = 1 ∧ P.cell ⊤ 1 0 (fun _ => .red) = 1 := by
  unfold cell
  decide +kernel

example : P.dp ⊤ 1 0 (fun _ => .red) = P.cell ⊤ 1 0 (fun _ => .red) :=
  dp_eq_cell (by decide +kernel) ⊤ 1 0 (by rw [bagColorings, Fintype.mem_piFinset]; decide +kernel)

/-! ### The hypotheses are needed -/

private theorem solution_S : S.IsTreeDietSolution ⊤ 1 bS := by
  refine ⟨by decide +kernel, fun b' hb' => ?_⟩
  have hl : ((S.withBags bS).lostEdges ⊤).card = 2 := by decide +kernel
  have key : ∀ b' : Fin 3 → Finset (Fin 3), S.IsDTreeDiet 1 b' →
      2 ≤ ((S.withBags b').lostEdges ⊤).card := by
    decide +kernel
  rw [hl]
  exact key b' hb'

/-- Without connected occurrences the conclusion fails: `S` has an empty root bag, width `2` and
the solution `bS` for `d = 2 - 1`, but the dynamic program with target `1` returns `2`, counting an
edge at each child, while `bS` keeps one of the three edges. -/
example : ¬S.IsConnectedOccurrences ∧ S.bag 0 = ∅ ∧ S.width = 2 ∧
    S.IsTreeDietSolution ⊤ (2 - 1) bS ∧ S.dp ⊤ 1 0 (fun _ => .red) = 2 ∧
    S.dp ⊤ 1 0 (fun _ => .red) ≠
      (((⊤ : SimpleGraph (Fin 3)).edgeFinset.card - ((S.withBags bS).lostEdges ⊤).card : ℕ) :
        WithBot ℕ) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, solution_S, by decide +kernel,
    by decide +kernel⟩

private theorem solution_R : R.IsTreeDietSolution ⊤ 1 bR := by
  refine ⟨by decide +kernel, fun b' hb' => ?_⟩
  have hl : ((R.withBags bR).lostEdges ⊤).card = 2 := by decide +kernel
  have key : ∀ b' : Fin 1 → Finset (Fin 3), R.IsDTreeDiet 1 b' →
      2 ≤ ((R.withBags b').lostEdges ⊤).card := by
    decide +kernel
  rw [hl]
  exact key b' hb'

/-- Without an empty root bag the conclusion fails: `R` has connected occurrences, width `2` and
the solution `bR` for `d = 2 - 1`, but the dynamic program with target `1` returns `0`, while `bR`
keeps the edge `s(0, 1)`. -/
example : R.IsConnectedOccurrences ∧ R.bag 0 ≠ ∅ ∧ R.width = 2 ∧
    R.IsTreeDietSolution ⊤ (2 - 1) bR ∧ R.dp ⊤ 1 0 (fun _ => .red) = 0 ∧
    R.dp ⊤ 1 0 (fun _ => .red) ≠
      (((⊤ : SimpleGraph (Fin 3)).edgeFinset.card - ((R.withBags bR).lostEdges ⊤).card : ℕ) :
        WithBot ℕ) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, solution_R, by decide +kernel,
    by decide +kernel⟩

/-- For a `(2 - 1)`-tree-diet of `P3` that is no solution the conclusion fails: emptying every bag
loses all three edges, while the dynamic program with target `1` returns `2`. -/
example : P3.IsDTreeDiet (2 - 1) (fun _ => ∅) ∧ ¬P3.IsTreeDietSolution ⊤ (2 - 1) (fun _ => ∅) ∧
    P3.dp ⊤ 1 0 (fun _ => .red) ≠
      (((⊤ : SimpleGraph (Fin 3)).edgeFinset.card -
        ((P3.withBags fun _ => ∅).lostEdges ⊤).card : ℕ) : WithBot ℕ) := by
  refine ⟨by decide +kernel, fun h => ?_, by decide +kernel⟩
  have := h.2 bP3 (by decide +kernel)
  revert this
  decide +kernel

end DomainsTest.Biology.ComputationalBiology.TreeDietCorrectness
