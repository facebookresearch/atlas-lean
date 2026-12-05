/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TreeDietRecurrence
public import Mathlib.Data.Fin.VecNotation

/-! Tests for the recurrence for the cells of the tree-diet dynamic program.

The trees have vertex type `Fin 2` and the graph is the single edge `⊤`, `s(0, 1)`.

* `C` is the root `0` with children `1` and `2`, every bag `{0, 1}`. With both vertices orange at
  the root and target `1`, the cell is `1`: the edge is kept in one child only, as (R4) asks, and
  the theorem gives the value of the recurrence.
* `D` is the path `0 → 1 → 2` with bags `{0, 1}`, `{0, 1}`, `{1}`.
* `B` is `C` with root bag `{0}`, whose occurrences of `1` are not connected: with `0` green at the
  root the cell is `1` but the recurrence counts the edge at both children, `2`.
* With both vertices green at the root of `C` and target `0`, too many for the target, the cell is
  `⊥` but the recurrence is `0`.
* `A` is the path `0 → 1` with bags `{0}`, `{0, 1}`. A coloring of the root that is green at
  vertex `1`, outside the root's bag, is no bag coloring: there the cell is `1` but the recurrence
  is `0`.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.TreeDietRecurrence

open Domains.Biology.ComputationalBiology.TreeDiet RootedBagTree

/-- The root `0` with children `1` and `2`, every bag `{0, 1}`. -/
abbrev C : RootedBagTree (Fin 2) where
  n := 2
  parent := ![0, 0, 0]
  parent_zero := rfl
  parent_lt := by decide
  bag := ![{0, 1}, {0, 1}, {0, 1}]

/-- The path `0 → 1 → 2` with bags `{0, 1}`, `{0, 1}`, `{1}`. -/
abbrev D : RootedBagTree (Fin 2) where
  n := 2
  parent := ![0, 0, 1]
  parent_zero := rfl
  parent_lt := by decide
  bag := ![{0, 1}, {0, 1}, {1}]

/-- The root `0` with children `1` and `2`, bags `{0}`, `{0, 1}`, `{0, 1}`. -/
abbrev B : RootedBagTree (Fin 2) where
  n := 2
  parent := ![0, 0, 0]
  parent_zero := rfl
  parent_lt := by decide
  bag := ![{0}, {0, 1}, {0, 1}]

/-- The path `0 → 1` with bags `{0}`, `{0, 1}`. -/
abbrev A : RootedBagTree (Fin 2) where
  n := 1
  parent := ![0, 0]
  parent_zero := rfl
  parent_lt := by decide
  bag := ![{0}, {0, 1}]

example : C.IsConnectedOccurrences ∧ D.IsConnectedOccurrences ∧ A.IsConnectedOccurrences ∧
    ¬B.IsConnectedOccurrences := by
  decide +kernel

/-! ### Worked cases -/

/-- Both vertices orange at the root of `C`: the edge is green together in one child only. -/
example : C.cell ⊤ 1 0 (fun _ => .orange) = 1 := by
  unfold cell
  decide +kernel

/-- The recurrence at the root of `C`, by the theorem: the best assignment map sends both
orange vertices to one child, where the edge is counted once. -/
example : C.recurrence ⊤ (C.cell ⊤ 1) 0 (fun _ => .orange) = 1 := by
  rw [← cell_eq_recurrence C (by decide +kernel) ⊤ 1 0 _ (by decide +kernel) (by decide +kernel)]
  unfold cell
  decide +kernel

/-- At the inner node `1` of the path `D`, with both vertices green there, the edge is not below
it, and the leaf `2` holds only vertex `1`. -/
example : D.cell ⊤ 1 1 (fun _ => .green) = 0 ∧
    D.recurrence ⊤ (D.cell ⊤ 1) 1 (fun _ => .green) = 0 := by
  have h := cell_eq_recurrence D (by decide +kernel) ⊤ 1 1 (fun _ => .green) (by decide +kernel)
    (by decide +kernel)
  have h0 : D.cell ⊤ 1 1 (fun _ => .green) = 0 := by
    unfold cell
    decide +kernel
  exact ⟨h0, h ▸ h0⟩

/-! ### The hypotheses are needed -/

/-- Without connected occurrences, the recurrence counts the edge at both children of the root. -/
example : B.cell ⊤ 1 0 ![.green, .red] = 1 ∧
    B.recurrence ⊤ (B.cell ⊤ 1) 0 ![.green, .red] = 2 := by
  unfold cell recurrence
  decide +kernel

/-- With more green vertices at `i` than the target allows, the cell is `⊥` but the recurrence is
not. -/
example : C.cell ⊤ 0 0 (fun _ => .green) = ⊥ ∧
    C.recurrence ⊤ (C.cell ⊤ 0) 0 (fun _ => .green) = 0 := by
  unfold cell recurrence
  decide +kernel

/-- A coloring of the root of `A` that is green at vertex `1`, outside the bag, is no bag
coloring, and there the cell is `1` but the recurrence is `0`. -/
example : (fun _ => Color.green) ∉ bagColorings (A.bag 0) ∧ A.cell ⊤ 1 0 (fun _ => .green) = 1 ∧
    A.recurrence ⊤ (A.cell ⊤ 1) 0 (fun _ => .green) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [bagColorings, Fintype.mem_piFinset]
    decide +kernel
  · unfold cell recurrence
    decide +kernel

end DomainsTest.Biology.ComputationalBiology.TreeDietRecurrence
