/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphEmitterHost

/-! # Quadratic valid-input and complete cleanup tests

These cases check the pre-existing graph encoding, exact canonical matrix output, and real
host halt with false state and all non-output stacks empty. They make no arbitrary-graph
polynomial-time claim.
-/

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Karp
open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget
open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

example (n : ℕ) (es : List (ℕ × ℕ)) :
    (graphChunks n es).length ≤
      (12 * n + 9 * (nonloops es).length) * (20 * (3 * n + 1) + 2) :=
  graphChunks_length_le n es

example (n : ℕ) (es : List (ℕ × ℕ)) :
    validTime n es ≤ 100000 * (n + 1 + (edgeWords es).length + 1) ^ 2 :=
  validTime_length_le n es

example (x : List Bool) : ∃ n es, reduceCol x = encodeE n es ∧
    ∀ e ∈ es, e.1 < n ∧ e.2 < n := reduceCol_valid_graph x

example : RunLe
    (Cslib.Complexity.Host.rprog emitterComp .X .O Cslib.Complexity.SatVerifier.Sym.bit
      .readN .done)
    ((Cslib.Complexity.Host.rtime emitterComp .X .O Cslib.Complexity.SatVerifier.Sym.bit
      .readN .done validPoly).eval (encodeE 3 [(1, 2), (1, 1), (1, 2)]).length)
    ⟨some (.ph .m1), false, update (fun _ => []) .inp (encodeE 3 [(1, 2), (1, 1), (1, 2)])⟩
    ⟨none, false, update (fun _ => []) (.comp .O)
      (bitEncode (instanceOfGraph 3 [(1, 2), (1, 1), (1, 2)]))⟩ :=
  valid_host_run 3 [(1, 2), (1, 1), (1, 2)] (by simp)
