/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.ComputerScience.WcagContrastAndTargetSize

/-!
# Contrast and pointer-target requirements in WCAG 2.2

These predicates express the cited version's conformance criteria. Scope and exception
arguments are facts established under the corresponding success criterion, rather than
permissions to waive a requirement. They do not model an individual reader's acuity or
predict an abrupt change in legibility at a contrast threshold.
-/

namespace WCAG22

-- Named proofs of the `Nat.AtLeastTwo` side conditions of the real numerals below, so that the
-- public definitions mention these public theorems rather than private auxiliary proofs.
public theorem atLeastTwo_three : Nat.AtLeastTwo 3 := ⟨by decide⟩
public theorem atLeastTwo_seven : Nat.AtLeastTwo 7 := ⟨by decide⟩
public theorem atLeastTwo_fourteen : Nat.AtLeastTwo 14 := ⟨by decide⟩
public theorem atLeastTwo_eighteen : Nat.AtLeastTwo 18 := ⟨by decide⟩
public theorem atLeastTwo_twentyFour : Nat.AtLeastTwo 24 := ⟨by decide⟩
public theorem atLeastTwo_fortyFour : Nat.AtLeastTwo 44 := ⟨by decide⟩
public theorem atLeastTwo_twoHundredFiftyFive : Nat.AtLeastTwo 255 := ⟨by decide⟩

attribute [local instance 2000] atLeastTwo_three atLeastTwo_seven atLeastTwo_fourteen
  atLeastTwo_eighteen atLeastTwo_twentyFour atLeastTwo_fortyFour atLeastTwo_twoHundredFiftyFive

end WCAG22
