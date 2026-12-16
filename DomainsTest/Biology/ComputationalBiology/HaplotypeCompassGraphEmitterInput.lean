/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphEmitterInputRuns

/-! # Physical vertex-count parsing tests

The runs check empty input, true/false count bits, and retained counter/output stacks.
Full graph parsing and whole-emitter time bounds are separate obligations.
-/

open Turing Function MetaMathlibExt.TM2Program
open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

private def empty : ∀ k, List (Γ k) := fun _ => []

example : Run prog 1 ⟨some .readN, false, empty⟩ ⟨some .done, true, empty⟩ :=
  run_readN_empty false empty rfl

example (xs : List Bool) : Run prog 1
    ⟨some .readN, false, update empty .X (inputBits (true :: xs))⟩
    ⟨some .readN, true, readNTrue (update empty .X (inputBits (true :: xs)))⟩ :=
  run_readN_true xs false (update empty .X (inputBits (true :: xs))) rfl

example (xs : List Bool) : Run prog 1
    ⟨some .readN, true, update empty .X (inputBits (false :: xs))⟩
    ⟨some .vertexLoop, false,
      update (update (update empty .X (inputBits (false :: xs))) .X (inputBits xs)) .W [true]⟩ :=
  run_readN_false xs true (update empty .X (inputBits (false :: xs))) rfl

example (xs : List Bool) : Run prog 3
    ⟨some .readN, false, prefixState 0 (cnt true 3 ++ xs)⟩
    ⟨some .readN, true, prefixState 3 xs⟩ :=
  run_readN_prefix 3 0 xs false

-- Zero true bits preserve an arbitrary initial state and every existing counter.
example (v : Bool) (xs : List Bool) : Run prog 0
    ⟨some .readN, v, prefixState 7 xs⟩ ⟨some .readN, v, prefixState 7 xs⟩ :=
  run_readN_prefix 0 7 xs v

-- The delimiter closes three read units and establishes width ten and budget twelve.
example (xs : List Bool) : Run prog 4
    ⟨some .readN, false, prefixState 0 (cnt true 3 ++ false :: xs)⟩
    ⟨some .vertexLoop, false, vertexStart 3 xs⟩ :=
  run_readN_count 3 xs false

-- Missing a delimiter rejects after the complete true word has been consumed.
example : Run prog 4 ⟨some .readN, true, prefixState 0 (cnt true 3)⟩
    ⟨some .done, true, prefixState 3 []⟩ :=
  run_readN_no_delimiter 3 true
