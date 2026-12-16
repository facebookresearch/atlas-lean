/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphEmitterValidRuns
import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphEmitterRejectRuns

/-! # Complete valid-word and physical rejection tests

The canonical output is checked on complete main-machine executions. The rejection tests
check incomplete pairs and invalid loop endpoints without asserting all-word time bounds.
-/

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Karp
open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget
open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

private def bound (n : ℕ) (es : List (ℕ × ℕ)) : ℕ :=
  n + 1 + (n * (12 * (54 * n + 50) + 2) + 1) + es.length * (505 * n + 469) + 1 +
    (711 * (4 * n + 3 * (nonloops es).length) + 709 * (3 * n + 1) +
      (graphChunks n es).length + 614)

example : ∃ U, RunLe prog (bound 0 [])
    ⟨some .readN, false, prefixState 0 (encodeE 0 [])⟩
    ⟨some .done, false, U⟩ ∧ U .O = bitEncode (instanceOfGraph 0 []) :=
  run_valid_graph_canonical 0 [] (by simp) false

example : ∃ U, RunLe prog (bound 1 [])
    ⟨some .readN, true, prefixState 0 (encodeE 1 [])⟩
    ⟨some .done, false, U⟩ ∧ U .O = bitEncode (instanceOfGraph 1 []) :=
  run_valid_graph_canonical 1 [] (by simp) true

-- Repeated nonloops and a valid loop retain the exact pre-existing instance encoding.
example : ∃ U, RunLe prog (bound 3 [(1, 2), (1, 1), (1, 2)])
    ⟨some .readN, false, prefixState 0 (encodeE 3 [(1, 2), (1, 1), (1, 2)])⟩
    ⟨some .done, false, U⟩ ∧
      U .O = bitEncode (instanceOfGraph 3 [(1, 2), (1, 1), (1, 2)]) :=
  run_valid_graph_canonical 3 [(1, 2), (1, 1), (1, 2)] (by simp) false

-- A dangling second endpoint rejects after its first endpoint and delimiter were consumed.
example (z : List Bool) : Run prog 4
    ⟨some (.edgeRead true), false, edgeState 3 12 0 0 (cnt true 2 ++ [false]) z⟩
    ⟨some .done, true, edgeState 3 12 2 0 [] z⟩ :=
  run_incomplete_pair 3 12 2 0 z false

-- Invalid loop endpoints reject at the range check, before the loop can be discarded.
example (xs z : List Bool) : RunLe prog 13
    ⟨some (.compare .firstBound), true, edgeState 3 12 3 3 xs z⟩
    ⟨some .done, false, edgeState 3 12 3 3 xs z⟩ :=
  run_invalid_first_bound 3 12 3 3 le_rfl xs z true
