/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphEmitterFinishRuns

/-! # Host-converter and output-transfer tests

The tests check raw versus framed canonical payloads, earlier output suffixes, row order,
physical transfer counters, and exact next labels. Full-emitter correctness is not asserted.
-/

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding
open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

private def empty : ∀ k, List (Γ k) := fun _ => []
private def converterStart (n : ℕ) (out : List Bool) : ∀ k, List (Γ k) :=
  update (update empty (.un .A) (cnt EmitSS.U n)) .O out

example (out : List Bool) : ∃ w T, RunLe prog 2436
    ⟨some (.budget (.emit .hv)), true, converterStart 3 out⟩
    ⟨some .finishSeparator, w, T⟩ ∧
    T .O = Computability.encodeNat 3 ++ out ∧
    T (.un .A) = [] ∧ T (.un .H) = [] ∧ T (.un .T) = [] ∧ T .X = [] ∧
    Frame unaryEmbedding (converterStart 3 out) T :=
  run_budget_converter 3 out true (converterStart 3 out) rfl rfl rfl rfl rfl

example (out : List Bool) : ∃ T, RunLe prog 2428
    ⟨some (.width (.emit .hv)), false, converterStart 3 out⟩
    ⟨some .done, false, T⟩ ∧ T .O = delimit (Computability.encodeNat 3) ++ out ∧
    T (.un .A) = [] ∧ T (.un .H) = [] ∧ T (.un .T) = [] ∧
    Frame unaryEmbedding (converterStart 3 out) T :=
  run_width_converter 3 out false (converterStart 3 out) rfl rfl rfl rfl

example (bits out : List Bool) : ∃ w T, Run prog (bits.length + 1)
    ⟨some .finishRows, true, update (update empty .Z bits.reverse) .O out⟩
    ⟨some .finishWidth, w, T⟩ ∧ T .Z = [] ∧ T .O = bits ++ out ∧
    ∀ k, k ≠ .Z → k ≠ .O → T k = update (update empty .Z bits.reverse) .O out k :=
  run_finish_rows bits out true (update (update empty .Z bits.reverse) .O out) rfl rfl

example (out : List Bool) : Run prog 1 ⟨some .finishSeparator, false, update empty .O out⟩
    ⟨some .finishRows, false, update (update empty .O out) .O (false :: out)⟩ :=
  run_finish_separator false (update empty .O out)

example : Run prog 4 ⟨some .finishWidth, true, update empty .W (cnt true 3)⟩
    ⟨some (.width (.emit .hv)), false,
      update (update (update empty .W (cnt true 3)) .W []) (.un .A) (cnt EmitSS.U 3)⟩ :=
  run_finish_width 3 true (update empty .W (cnt true 3)) rfl rfl

example : Run prog 4 ⟨some .finishBudget, false, update empty .Kb (cnt true 3)⟩
    ⟨some (.budget (.emit .hv)), false,
      update (update (update empty .Kb (cnt true 3)) .Kb []) (.un .A) (cnt EmitSS.U 3)⟩ :=
  run_finish_budget 3 false (update empty .Kb (cnt true 3)) rfl rfl
