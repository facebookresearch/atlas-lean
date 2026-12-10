/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortOuterConcrete
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.TM2Callable

@[expose] public section

/-! # A return label for the concrete outer short search -/

namespace Cslib.Complexity.ClosestShortOuter

open Turing Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open PermutationConsensus.ClosestSearch.ShortLocalTrace
open Cslib.Complexity.Internal.TM2Callable (returnCfg returnProg return_runLe)

set_option autoImplicit false

/- The concrete host's callable program. Its single halt label is `none`; the corresponding
control state in a live configuration is `some none`. -/
noncomputable abbrev callable := returnProg concrete.machine.m

/- A prepared canonical root returns to the single designated label with exactly one answer bit
on the host output stack, before executing the final halt. -/
theorem concrete_root_return (x : List ℕ) (xs : List (List ℕ)) (d : ℕ)
    (valid : PermutationConsensus.wellFormed (x :: xs) = true) :
    let startWord := rootWord x xs d
    let W := (bitEncode x).length
    let R := (bitEncode (x :: xs)).length
    let b := PermutationConsensus.accepts (.moves .shortBlock) .closest none (x :: xs, d)
    RunLe callable
      (concrete.haltTime startWord.length (payloadBound W R d) (frameBound W R d)
        (localBound W R x.length d (x :: xs).length (innerBound W d)) (visitCap d))
      (returnCfg none (initList concrete.machine startWord))
      ⟨some none, false, update (fun _ => []) .output [b]⟩ := by
  have h := return_runLe (concrete_root_run x xs d valid)
  rwa [Host.haltList_eq] at h

end Cslib.Complexity.ClosestShortOuter
