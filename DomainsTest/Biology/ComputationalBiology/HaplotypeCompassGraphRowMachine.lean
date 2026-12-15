/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphRowMachine

namespace DomainsTest.Biology.ComputationalBiology.HaplotypeCompassGraphRowMachine

open Turing Function MetaMathlibExt.TM2Program
open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitRow

private def observe : TM2.Cfg Γ Lab Bool → Option Lab × Bool × List (List Bool)
  | ⟨l, v, S⟩ => (l, v, [S .W, S .L, S .R, S .T, S .A, S .B, S .C, S .Z])

private theorem observe_injective : Function.Injective observe := by
  rintro ⟨l, v, S⟩ ⟨l', v', S'⟩ h
  simp [observe] at h
  obtain ⟨hl, hv, hW, hL, hR, hT, hA, hB, hC, hZ⟩ := h
  cases hl
  cases hv
  congr 1
  funext k
  cases k <;> assumption

private def execute (same : Bool) (n : ℕ) (c : TM2.Cfg Γ Lab Bool) :
    Option (TM2.Cfg Γ Lab Bool) :=
  (flip Option.bind (TM2.step (prog same)))^[n] (some c)

private theorem run_of_observe (same : Bool) (n : ℕ) (c d : TM2.Cfg Γ Lab Bool)
    (h : (execute same n c).map observe = some (observe d)) : Run (prog same) n c d := by
  change execute same n c = some d
  cases he : execute same n c with
  | none => simp [he] at h
  | some a =>
    have ha : observe a = observe d := by simpa [he] using h
    have had : a = d := observe_injective ha
    exact congrArg some had

private def initial (width left right : ℕ) : ∀ k, List (Γ k)
  | .W => cnt true width
  | .L => cnt true left
  | .R => cnt true right
  | _ => []

private def finished (width left right : ℕ) (same : Bool) : ∀ k, List (Γ k)
  | .Z => (rowChunk width ⟨left, right, same⟩).reverse
  | k => initial width left right k

-- The zero-column boundary still prints the row's enclosing delimiter.
example : Run (prog false) 10 ⟨some .copyL, false, initial 0 0 0⟩
    ⟨some .done, false, finished 0 0 0 false⟩ :=
  run_of_observe false 10 _ _ (by decide)

-- A negative constraint prints the opposite allele at the right position.
example : Run (prog false) 19 ⟨some .copyL, false, initial 1 1 0⟩
    ⟨some .done, false, finished 1 1 0 false⟩ :=
  run_of_observe false 19 _ _ (by decide)

-- Both covered sites are printed, with all counters restored and scratch empty.
example : Run (prog false) 26 ⟨some .copyL, false, initial 2 0 1⟩
    ⟨some .done, false, finished 2 0 1 false⟩ :=
  run_of_observe false 26 _ _ (by decide)

-- The same two positions implement equality when the phase flag is true.
example : Run (prog true) 26 ⟨some .copyL, false, initial 2 0 1⟩
    ⟨some .done, false, finished 2 0 1 true⟩ :=
  run_of_observe true 26 _ _ (by decide)

end DomainsTest.Biology.ComputationalBiology.HaplotypeCompassGraphRowMachine
