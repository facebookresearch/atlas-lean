/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.FulkersonChenAnstee
import Mathlib.Data.Fin.VecNotation

open Digraph.DegreeRealization Finset

-- The ordinary rectangular margins are feasible: fill (0,1), (0,2) and (1,1).
-- But that last cell is a loop. Every unrestricted Gale–Ryser prefix passes; once the
-- diagonal is excluded, the first two rows demand 3 arcs through columns of capacity 2.
private def a : Fin 3 → ℕ := ![2, 1, 0]
private def b : Fin 3 → ℕ := ![0, 2, 1]
example : ∀ k : Fin 4, ∑ i ∈ initial 3 k.val, a i ≤ ∑ j, min (b j) k.val := by decide +kernel
example : capacity b {0, 1} = 2 ∧ (∑ i ∈ ({0, 1} : Finset (Fin 3)), a i) = 3 := by decide +kernel
example : diagnose a b = some (.rows {0, 1}) := by decide +kernel
example : ¬∃ G, Realizes G a b := obstruction_impossible (o := .rows {0, 1}) (by
  change capacity b {0, 1} < ∑ i ∈ ({0, 1} : Finset (Fin 3)), a i
  decide +kernel)

-- Renumber both margins together: the violated subset is reported on the *input* labels.
example : diagnose ![0, 2, 1] ![1, 0, 2] = some (.rows {1, 2}) := by decide +kernel
-- Changing only the indegree permutation changes feasibility even though both degree
-- multisets are unchanged. The only realization is 0→1, 0→2, 1→2.
private def c : Fin 3 → ℕ := ![1, 1, 1]
private def good : Fin 3 → ℕ := ![0, 1, 2]
example : diagnose a good = none := by decide +kernel
example : Realizes (graphOf (construct a good)) a good := construct_spec (by decide +kernel)
example : construct a good = {(0, 1), (0, 2), (1, 2)} := by decide +kernel
-- Antiparallel arcs are permitted.
example : construct ![1, 1] ![1, 1] = {(0, 1), (1, 0)} := by decide +kernel
example : diagnose c a = none := by decide +kernel
example : diagnose ![0, 0, 0] ![1, 0, 0] = some .totals := by decide +kernel
example : diagnose (n := 0) (fun _ => 0) (fun _ => 0) = none := by decide +kernel
example : construct ![0] ![0] = ∅ := by decide +kernel

-- A tie in outdegree is broken by the paired indegree, not by separating the lists.
example : degreeLabels ![1, 2, 1, 1] ![0, 0, 2, 1] (List.finRange 4) = [1, 2, 3, 0] := by
  decide +kernel
example : (solve a good).toOption = some {(0, 1), (0, 2), (1, 2)} := by decide +kernel
example : (solve a b).toOption = none := by decide +kernel
-- On one vertex, degree one passes the unrestricted matrix check but requires a loop.
example : diagnose ![1] ![1] = some (.rows {0}) := by decide +kernel
