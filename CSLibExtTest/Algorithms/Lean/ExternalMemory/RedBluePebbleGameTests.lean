/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.ExternalMemory.RedBluePebbleGame
public import CSLibExt.Algorithms.Lean.ExternalMemory.RedBluePebbleMoves

/-!
# Tests for the Hong–Kung red–blue pebble game

Three small DAGs: a single vertex (an input and an output), the chain `0 → 1` and the join
`0, 1 → 2` of two inputs into one output. The calculation `input 0, input 1, compute 2, output 2`
of the join with three red pebbles has I/O cost `3`; with two red pebbles the vertex `2` cannot be
computed from its two predecessors.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.ExternalMemory.RedBluePebbleGameTests

open Cslib.Algorithms.Lean.Parallel.Brent
open Cslib.Algorithms.Lean.ExternalMemory.RedBluePebbleGame

/-- One vertex. -/
def single : Dag 1 := ⟨fun _ => [], by decide⟩

/-- The chain `0 → 1`. -/
def chain : Dag 2 := ⟨fun v => if v.val = 0 then [] else [0], by decide⟩

/-- The join `0, 1 → 2`. -/
def join : Dag 3 := ⟨fun v => if v.val = 2 then [0, 1] else [], by decide⟩

-- Inputs and outputs.
example : IsInput single 0 ∧ IsOutput single 0 := by decide
example : IsInput chain 0 ∧ ¬ IsOutput chain 0 ∧ ¬ IsInput chain 1 ∧ IsOutput chain 1 := by decide
example : IsInput join 0 ∧ IsInput join 1 ∧ ¬ IsInput join 2 ∧ IsOutput join 2 ∧
    ¬ IsOutput join 0 := by decide

-- The capacity assumption: `S` exceeds every in-degree.
example : inDegree join 2 = 2 := by decide
example : CapacityOK join 3 := by decide
example : ¬ CapacityOK join 2 := by decide

-- Initially the inputs hold blue pebbles and nothing else holds a pebble.
example : initial join = ⟨∅, {0, 1}⟩ := by decide

/-- The calculation `input 0, input 1, compute 2, output 2` of the join with three red pebbles. -/
def joinMoves : List (Move 3) := [.input 0, .input 1, .compute 2, .output 2]

theorem joinMoves_complete : IsComplete join 3 joinMoves :=
  ⟨_,
    .cons (Step.input (by decide) (by decide))
      (.cons (Step.input (by decide) (by decide))
        (.cons (Step.compute (by decide) (by decide) (by decide))
          (.cons (Step.output (by decide)) .nil))),
    by decide⟩

-- Its I/O cost counts the two reads and the write, not the compute.
example : ioCost joinMoves = 3 := by decide

-- So the minimum I/O complexity of the join with three red pebbles is at most `3`.
example : minIO join 3 ≤ 3 := minIO_le joinMoves_complete

-- With two red pebbles the vertex `2` cannot be computed from its two predecessors.
example (c : Config 3) (h : Step join 2 (.compute 2) ⟨{0, 1}, {0, 1}⟩ c) : False := by
  cases h with
  | compute _ _ hS => exact absurd hS (by decide)

-- Recomputation is allowed: delete the red pebble on `2`, then compute it again.
example : ∃ c, Run join 3 [.input 0, .input 1, .compute 2, .deleteRed 2, .compute 2]
    (initial join) c :=
  ⟨_,
    .cons (Step.input (by decide) (by decide))
      (.cons (Step.input (by decide) (by decide))
        (.cons (Step.compute (by decide) (by decide) (by decide))
          (.cons (Step.deleteRed (by decide))
            (.cons (Step.compute (by decide) (by decide) (by decide)) .nil))))⟩

-- Every complete calculation of the join writes the output (a non-input output).
example (ms : List (Move 3)) (h : IsComplete join 3 ms) : Move.output 2 ∈ ms :=
  output_mem_of_isComplete h (by decide) (by decide)

-- The capacity invariant: at most three vertices hold a red pebble along any run.
example (ms : List (Move 3)) (c : Config 3) (h : Run join 3 ms (initial join) c) :
    c.red.card ≤ 3 :=
  card_red_le_of_run_initial h

-- A DAG with one vertex is complete from the start: the minimum I/O complexity is `0`.
example : minIO single 1 = 0 := by
  have h : IsComplete single 1 [] := ⟨initial single, .nil, by decide⟩
  exact le_antisymm ((minIO_le h).trans (by simp [ioCost])) bot_le

-- The minimum I/O complexity is finite when the capacity assumption holds.
example : minIO join 3 < ⊤ := minIO_lt_top (by decide)

end Cslib.Algorithms.Lean.ExternalMemory.RedBluePebbleGameTests
