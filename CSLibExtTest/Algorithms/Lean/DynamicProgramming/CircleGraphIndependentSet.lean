/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.CircleGraphIndependentSet
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.CircleGraphIndependentSet
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fin.VecNotation

/-! Optimal witnesses on sparse coordinates, a labeled claw, and a nonforest circle graph. -/

namespace LinearChordDiagram.IndependentSet.Tests

open Finset MathlibExt.Combinatorics.RandomChordCrossings

-- The hub (200,700) crosses all three leaves. Leaves (600,900) and (400,1100) nest;
-- (100,300) lies outside the latter. None of these three leaves crosses another.
private def diagram : LinearChordDiagram where
  chords := {(200,700),(100,300),(600,900),(400,1100)}
  fst_lt_snd := by decide
  endpoints_ne := by decide

private def vertex : Fin 4 → diagram.chords :=
  ![⟨(200,700),by decide⟩,⟨(100,300),by decide⟩,⟨(600,900),by decide⟩,⟨(400,1100),by decide⟩]

private def label (c : diagram.chords) : Fin 4 :=
  if c.val.1 = 200 then 0 else if c.val.1 = 100 then 1 else if c.val.1 = 600 then 2 else 3

private def claw : SimpleGraph (Fin 4) := SimpleGraph.fromRel (fun u v => u = 0 ∧ v ≠ 0)
private instance : DecidableRel claw.Adj := fun _ _ => inferInstanceAs
  (Decidable (_ ≠ _ ∧ ((_ = 0 ∧ _ ≠ 0) ∨ (_ = 0 ∧ _ ≠ 0))))
private def model : claw ≃g crossingGraph diagram.chord where
  toFun := vertex
  invFun := label
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by
    intro i j
    exact (by decide : ∀ x y, (crossingGraph diagram.chord).Adj (vertex x) (vertex y) ↔
      claw.Adj x y) i j

private def prices (hub : ℤ) : Fin 4 → ℤ := ![hub,3,4,5]

-- On the graph labels, certify the optimum independently of any table reduction:
-- the three leaves have weight 12 and all independent competitors weigh at most 12.
private theorem claw_bound :
    ∀ s : Finset (Fin 4), claw.IsIndepSet s → ∑ i ∈ s, prices 10 i ≤ 12 := by
  decide

example : (solveGraph diagram model (prices 10)).1 = 12 := by
  obtain ⟨ind,val,best⟩ := solveGraph_spec diagram model (prices 10)
  have hi := claw_bound _ ind
  have lo := best {1,2,3} (by decide)
  have three : (∑ i ∈ ({1,2,3} : Finset (Fin 4)), prices 10 i) = 12 := by decide
  exact le_antisymm (val.trans_le hi) (three ▸ lo)

-- This endpoint word represents C₅: 0 4 1 0 2 1 3 2 4 3.
private def pentagon : LinearChordDiagram where
  chords := {(0,3),(2,5),(4,7),(6,9),(1,8)}
  fst_lt_snd := by decide
  endpoints_ne := by decide
private def empty : LinearChordDiagram where
  chords := ∅
  fst_lt_snd := by simp
  endpoints_ne := by simp

private def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def check : IO Unit := do
  let leaves : Finset (Fin 4) := {1,2,3}
  let hub : Finset (Fin 4) := {0}
  require (solveGraph diagram model (prices 10) == (12,leaves)) "nested plus disjoint leaves"
  require (solveGraph diagram model (prices 13) == (13,hub)) "weight is not cardinality"
  require (solveGraph diagram model (prices 12) == (12,hub)) "skip the final chord on equality"
  require (solveGraph diagram model (fun _ => (-3 : ℤ)) == (0,∅)) "empty beats all negative sets"
  let n := (ends diagram).card
  let t := table diagram (fun c => prices 10 (label c)) n
  require (n == 8 && t.size == 9 && (List.range 9).all (fun j => (t[j]?.getD #[]).size == j+1))
    "sparse endpoint labels compressed to eight ranks"
  require ((readCell diagram t 0 3).1 == 3 && (readCell diagram t 4 7).1 == 4)
    "outside and inside contributions to the final take"
  let cycle := solve pentagon (fun _ => 1 : pentagon.chords → ℕ)
  require (cycle.1 == 2 && cycle.2.card == 2 &&
    decide ((crossingGraph pentagon.chord).IsIndepSet cycle.2)) "odd cycle independent witness"
  require (solve empty (fun _ => 0 : empty.chords → ℤ) == (0,∅)) "empty diagram"

#eval check

end LinearChordDiagram.IndependentSet.Tests
