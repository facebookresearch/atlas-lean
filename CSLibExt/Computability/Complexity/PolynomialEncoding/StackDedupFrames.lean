/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackCountMatches

/-!
# A last-occurrence deduplication scan on framed words

Check each payload against the unread suffix, using a copy of that suffix. If it has a later
occurrence, discard it; otherwise add its frame to the reverse accumulator. This matches
`List.dedup`'s retention rule and does not order or expand any raw binary name numerically.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- Map the count scan onto suffix-copy stacks 4–7, query stack 1 and compare scratch 8–9. -/
def suffixCountIndices : Fin 7 ↪ Fin 11 where
  toFun i := match i.val with
    | 0 => 4
    | 1 => 5
    | 2 => 6
    | 3 => 7
    | 4 => 1
    | 5 => 8
    | _ => 9
  inj' := by decide

/-- The count-subroutine layout in the larger deduplication machine. -/
def suffixCountLayout (l : Fin 11 ↪ K) : Fin 7 ↪ K := suffixCountIndices.trans l

/-- Clear the count, then emit or discard the current payload. -/
noncomputable def finishDedupPayload (l : Fin 11 ↪ K) (keep : Bool) : Program K Bool :=
  bind (clear (l 7)) fun _ =>
    bind (if keep then frame (l 1) (l 3) else clear (l 1)) fun _ => pure true

/-- Pop a frame, count its appearances in the unread suffix, and take the matching branch.
The suffix-copy scratch is slot 10; all count registers have distinct identities. -/
noncomputable def dedupFrameStep (l : Fin 11 ↪ K) : Program K Bool :=
  bind (empty (l 0)) fun done =>
    if done then pure false else
      bind (splitFrame (l 0) (l 1) (l 2)) fun _ =>
        bind (bind (copy (l 0) (l 4) (l 10))
          (fun _ => countFramedMatches (suffixCountLayout l))) fun _ =>
            bind (empty (l 7)) (finishDedupPayload l)

/-- The whole scan produces the reverse concatenation of the retained name frames. -/
noncomputable def dedupFrames (l : Fin 11 ↪ K) : Program K Unit := iterate (dedupFrameStep l)

end Cslib.Complexity.PolynomialEncoding.StackWords
