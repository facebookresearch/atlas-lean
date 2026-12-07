/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Propositional.CNF.ResolutionInterpolation

namespace Cslib.Logic.LegacyPL.CNF.ResolutionInterpolation

private def left : CNF := [[(0, true), (1, true)], [(0, false), (2, true)]]
private def right : CNF := [[(1, false)], [(2, false)]]

/-- Resolve first on the left-only variable 0, then on the two common variables. -/
private def exampleProof : ResolutionProof := #[
  .leaf [(0, true), (1, true)],
  .leaf [(0, false), (2, true)],
  .resolve 0 0 1 [(1, true), (2, true)],
  .leaf [(1, false)],
  .resolve 1 2 3 [(2, true)],
  .leaf [(2, false)],
  .resolve 2 4 5 []]

example : exampleProof.check (left ++ right) [] = true := by decide +kernel

-- Check literal projection, left-only disjunction, and the exact shared parent references.
example : extract left right exampleProof = #[
    .literalRow [(1, true)], .literalRow [(2, true)], .disj 0 1, .top,
    .conj 2 3, .top, .conj 4 5] := by decide +kernel

-- Changing variable 0 does not affect the output. Either common variable suffices.
example : (extract left right exampleProof).eval (· == 1) = true := by decide +kernel
example : (extract left right exampleProof).eval (· == 2) = true := by decide +kernel
example : (extract left right exampleProof).eval (· == 0) = false := by decide +kernel

private def commonPivot : ResolutionProof :=
  #[.leaf [(1, true)], .leaf [(1, false)], .resolve 1 0 1 []]

-- For a common pivot, disjunction would wrongly turn this interpolant into true.
example : commonPivot.check [[(1, true)], [(1, false)]] [] = true := by decide +kernel
example : (extract [[(1, true)]] [[(1, false)]] commonPivot).eval (fun _ => false) = false :=
  by decide +kernel
example : (extract [[(1, true)]] [[(1, false)]] commonPivot).eval (fun _ => true) = true :=
  by decide +kernel

-- An input in both formulas uses the left label, preserving the sign of its common literal.
example : extract [[(3, false)]] [[(3, false)]] #[.leaf [(3, false)]] =
    #[.literalRow [(3, false)]] := by decide +kernel

-- The same input label is read by two different gates, without copying its literal row.
private def sharingProof : ResolutionProof := #[
  .leaf [(0, true), (1, true)], .leaf [(0, false)], .leaf [(1, false)],
  .resolve 0 0 1 [(1, true)], .resolve 1 0 2 [(0, true)],
  .leaf [(0, false), (1, false)], .resolve 0 4 5 [(1, false)], .resolve 1 3 6 []]

private def sharingLeft : CNF := [[(0, true), (1, true)]]
private def sharingRight : CNF := [[(0, false)], [(1, false)], [(0, false), (1, false)]]

example : sharingProof.check (sharingLeft ++ sharingRight) [] = true := by decide +kernel
example : extract sharingLeft sharingRight sharingProof = #[
    .literalRow [(0, true), (1, true)], .top, .top, .conj 0 1, .conj 0 2, .top,
    .conj 4 5, .conj 3 6] := by decide +kernel
example : (extract sharingLeft sharingRight sharingProof).storageSize = 10 := by decide +kernel
-- This counts the leaf lists, not the larger sum obtained by including resolvent lists.
example : (sharingProof.toList.map leafLiteralCount).sum = 6 := by decide +kernel

-- An empty clause from A and an empty clause from B give opposite constant interpolants.
example : (extract [[]] [] #[.leaf []]).eval (fun _ => true) = false := by decide +kernel
example : (extract [] [[]] #[.leaf []]).eval (fun _ => false) = true := by decide +kernel

-- Both distinct common variables survive, even when a literal row feeds multiple gates.
example : (extract left right exampleProof).inputVars = {1, 2} := by decide +kernel
example : (extract sharingLeft sharingRight sharingProof).inputVars = {0, 1} := by
  decide +kernel

-- A negative common literal from the left formula is evaluated with its sign.
example : (extract [[(3, false)]] [[(3, true)]]
    #[.leaf [(3, true)], .leaf [(3, false)], .resolve 3 0 1 []]).eval (fun _ => false) = true := by
  decide +kernel

-- A right-only pivot, like a common pivot, takes conjunction.
example : extract [[(1, true)]] [[(1, false), (2, true)], [(2, false)]]
    #[.leaf [(1, true)], .leaf [(1, false), (2, true)], .resolve 1 0 1 [(2, true)],
      .leaf [(2, false)], .resolve 2 2 3 []] =
    #[.literalRow [(1, true)], .top, .conj 0 1, .top, .conj 2 3] := by decide +kernel

-- Missing gates and a non-backward reference have the documented default value.
example : Circuit.eval #[] (fun _ => true) = false := by decide +kernel
example : Circuit.evalAt #[.disj 1 1, .top] (fun _ => true) 0 = false := by decide +kernel

end Cslib.Logic.LegacyPL.CNF.ResolutionInterpolation
