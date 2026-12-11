/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FourColor.Kempe

/-! # Chromograms, trace matching and Kempe closure -/

namespace MetaMathlibExt.FourColor

open Color GramSymbol

/-! ### Balanced chromograms -/

-- One chord whose ends differ in colour, around a skipped edge: balanced with even parity.
example : gramBalanced 0 false [gpush, gskip, gpop1] = true := by decide
example : gramBalanced 0 true [gpush, gskip, gpop1] = false := by decide

-- Closing a chord that is not open, or leaving one open, is unbalanced.
example : gramBalanced 0 false [gpop0, gpush] = false := by decide
example : gramBalanced 0 false [gpush] = false := by decide
example : gramBalanced 1 false [gpop0] = true := by decide

-- The balance context of a chromogram is unique.
example : gramBalanced 1 false [gpush, gskip, gpop1] ≠ true := fun h =>
  absurd (balanced_inj (by decide : gramBalanced 0 false [gpush, gskip, gpop1] = true) h).1
    (by decide)

/-! ### Matching traces -/

-- The trace `[c3, c1, c2]` of `[c1, c2, c3]` matches a chord from `c3` to `c2` around a `c1` edge.
example : matchg [] [c3, c1, c2] [gpush, gskip, gpop1] = true := by decide

-- It does not match the same chord with equal end colours, nor a chromogram of another length.
example : matchg [] [c3, c1, c2] [gpush, gskip, gpop0] = false := by decide
example : matchg [] [c3, c1, c2] [gpush, gpop1] = false := by decide

-- A trace can match several chromograms: `[c2, c2, c3, c3]` matches two chord structures.
example : matchg [] [c2, c2, c3, c3] [gpush, gpop0, gpush, gpop0] = true := by decide
example : matchg [] [c2, c2, c3, c3] [gpush, gpush, gpop1, gpop1] = true := by decide

-- A matching chromogram has the length of the trace.
example : [gpush, gskip, gpop1].length = [c3, c1, c2].length :=
  length_eq_of_matchg (lb := []) (by decide)

-- No trace containing `c0` matches a chromogram.
example (w : Chromogram) : matchg [] [c3, c0] w ≠ true := fun h =>
  matchg_memc0 h (by decide)

-- Matching ignores the even normalisation `etrace [c1, c3, c2] = [c1, c2, c3]`.
example : etrace [c1, c3, c2] = [c1, c2, c3] := by decide
example : matchg [] (etrace [c1, c3, c2]) [gskip, gpush, gpop1] = true :=
  (match_etrace _ _).trans (by decide)

/-! ### Partial chromograms -/

-- `cgram` completes a partial chromogram with the one closing symbol it needs.
example : cgram 0 false [gpush, gskip] = [gpush, gskip, gpop1] := by decide
example : cgram 0 false [gskip, gskip] = [gskip, gskip, gskip] := by decide

-- The partial trace `[c3, c1]` partially matches `[gpush, gskip]`, leaving `true` on the stack.
example : matchpg .bstack0 [c3, c1] [gpush, gskip] = true := by decide
example : matchg [] (ctrace [c3, c1]) (cgram 0 false [gpush, gskip]) = true :=
  (matchg_pg _ _ (by decide)).trans (by decide)

-- Bit stacks and bit lists are the same data.
example : (BitStack.ofList [true, false]).toList = [true, false] := rfl
example : BitStack.ofList [false, true] = .bpush0 (.bpush1 .bstack0) := rfl

-- Partial matching ignores swapping `c2` and `c3`.
example : matchpg .bstack0 (permt .e132 [c3, c1]) [gpush, gskip] = true :=
  (matchpg_flip _ _).trans (by decide)

/-! ### Chromogram operations of the Kempe induction -/

-- `gramNeg` flips the parity of the first unmatched closing symbol.
example : gramNeg [gpop0, gskip] = [gpop1, gskip] := by decide
example : gramNeg [gpush, gpop0, gpop1] = [gpush, gpop0, gpop0] := by decide
example : matchg [true] [c1, c2] (gramNeg [gskip, gpop0]) = true := by decide
example :
    matchg [true] [c1, c2] (gramNeg [gskip, gpop0]) = matchg [false] [c1, c2] [gskip, gpop0] :=
  match_gramNeg true _ _

-- `gramFlip` turns the first unmatched closing symbol into an opening one.
example : gramFlip [gpop0, gpop0] = [gpush, gpop1] := by decide
example : gramFlip [gpush, gpop0] = [gpush, gpop0, gpush] := by decide
example : gramFlip [] = [gpush] := by decide
example : matchg [] [c2, c3] (gramFlip [gpop0, gpop0]) = true :=
  (match_gramFlip _ _).trans (by decide)

-- `gramRot` rotates a balanced chromogram along with its traces, and fixes unbalanced ones.
example : gramRot [gpush, gskip, gpop1] = [gskip, gpush, gpop1] := by decide
example : gramRot [gpop0] = [gpop0] := by decide
example : matchg [] [c1, c2, c3] (gramRot [gpush, gskip, gpop1]) = true := by decide
example : matchg [] ([c3, c1, c2].rotate 1) (gramRot [gpush, gskip, gpop1]) = true :=
  (match_gramRot _ _).trans (by decide)

/-! ### Kempe closure -/

-- The predicate holding everywhere is not Kempe-closed: `[c0]` matches no chromogram.
example : ¬ KempeClosed fun _ => True := fun h => by
  obtain ⟨-, w, hw, -⟩ := h [c0] trivial
  exact matchg_memc0 hw (by decide)

-- The predicate holding nowhere is Kempe-closed.
example : KempeClosed fun _ => False := fun _ h => h.elim

-- A trace lies in the Kempe co-closure of any predicate it satisfies.
example : KempeCoclosure (· = [c3, c1, c2]) [c3, c1, c2] := fun _ _ h => ⟨_, rfl, h⟩

end MetaMathlibExt.FourColor
