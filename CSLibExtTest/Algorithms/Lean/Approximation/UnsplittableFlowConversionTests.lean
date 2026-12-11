/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Approximation.UnsplittableFlowConversion
import Mathlib.Data.Fin.VecNotation

/-! # Tests for single-source unsplittable flow conversion -/

open MathlibExt.ComputerScience.UnsplittableFlowConversionWanted

-- Edges `0 → 1`, `1 → 2`, `1 → 0` and `3 → 2`; demands of `3` and `2` go from `0` to `2` and `1`.
abbrev toy : Network where
  V := 4
  E := 4
  S := 2
  src := ![0, 1, 1, 3]
  tgt := ![1, 2, 0, 2]
  cap := ![5, 5, 5, 5]
  cost := ![1, 2, 7, 1]
  source := 0
  sink := ![2, 1]
  dem := ![3, 2]

-- `0 → 1 → 2` is a path, and so is the empty list from a vertex to itself.
example : IsPath toy 0 2 [0, 1] := by unfold IsPath; decide
example : IsPath toy 1 1 [] := by unfold IsPath; decide

-- Each clause of `IsPath` rules out a list: the empty list joins only a vertex to itself, the first
-- edge leaves the start, the last edge enters the end, edges chain, and no vertex repeats.
example : ¬ IsPath toy 0 2 [] := by unfold IsPath; decide
example : ¬ IsPath toy 0 2 [1] := by unfold IsPath; decide
example : ¬ IsPath toy 0 2 [0] := by unfold IsPath; decide
example : ¬ IsPath toy 0 2 [0, 3] := by unfold IsPath; decide
example : ¬ IsPath toy 0 0 [0, 2] := by unfold IsPath; decide

-- The supply is the total demand at the source and minus the demand at each sink.
example : supply toy 0 = 5 ∧ supply toy 1 = -2 ∧ supply toy 2 = -3 ∧ supply toy 3 = 0 := by
  decide +kernel

-- Routing demand `0` along `0 → 1 → 2` and demand `1` along `0 → 1` puts `3 + 2` on the shared
-- edge. The result is an unsplittable flow within the capacities, of cost `1 · 5 + 2 · 3 = 11`.
example : IsUnsplittable toy ![5, 3, 0, 0] := by
  refine ⟨![[0, 1], [0]], ?_, ?_⟩
  · unfold IsPath
    decide
  · decide +kernel
example : IsFlow toy ![5, 3, 0, 0] := by unfold IsFlow outflow supply; decide +kernel
example : IsCapacityFeasible toy ![5, 3, 0, 0] := by unfold IsCapacityFeasible; decide
example : totalCost toy ![5, 3, 0, 0] = 11 := by decide +kernel

-- `dmax` is the largest demand, wherever it comes, and `0` when there are no demands.
example : dmax toy = 3 := by decide
example : dmax { toy with S := 0, sink := Fin.elim0, dem := Fin.elim0 } = 0 := by decide

-- A network is valid only if no sink is the source.
example : IsValid toy := by unfold IsValid; decide
example : ¬ IsValid { toy with sink := ![2, 0] } := by unfold IsValid; decide

-- The refutation is available under the wanted statement's name.
example : ¬ conjecture := conjecture_refuted
