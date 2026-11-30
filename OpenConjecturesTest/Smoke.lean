/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import OpenConjectures.ComputerScience.ConstantRoundLCLTreeDecidability.Statement
import OpenConjectures.ComputerScience.GeneralizedStarHeightDecidability.Statement
import OpenConjectures.GraphTheory.BookRamseyNumbers.Helper.BinaryEncoding

/-! Import and boundary checks for the licensed conjecture statements. -/

open OpenConjectures.ComputerScience

#check ConstantRoundLCLTreeDecidability.conjecture
#check GeneralizedStarHeightDecidability.generalizedStarHeightDecidable
#check BookRamseyNumbers.conjecture

example : BookRamseyNumbers.encodeBits [false, false, true] = "001" := by decide
example : BookRamseyNumbers.decodeBits "001" = some [false, false, true] := by decide
example : BookRamseyNumbers.decodeBits "" = some [] := by decide
example : BookRamseyNumbers.decodeBits "012" = none := by decide
example : BookRamseyNumbers.decodeBits "０1" = none := by decide
example (bits : List Bool) :
    BookRamseyNumbers.decodeBits (BookRamseyNumbers.encodeBits bits) = some bits :=
  BookRamseyNumbers.decodeBits_encodeBits bits
example : BookRamseyNumbers.encodedConjecture ↔ BookRamseyNumbers.conjecture :=
  BookRamseyNumbers.encodedConjecture_iff

example : Function.Injective
    OpenConjectures.ComputerScience.GeneralizedStarHeightDecidability.encodeStarHeightInput :=
  OpenConjectures.ComputerScience.GeneralizedStarHeightDecidability.encodeStarHeightInput_injective

example : OpenConjectures.ComputerScience.ConstantRoundLCLTreeDecidability.joinBlocks [] = [] := rfl

-- These declarations describe propositions, not proofs of the conjectures.
#check_failure (show BookRamseyNumbers.conjecture from BookRamseyNumbers.conjecture)
