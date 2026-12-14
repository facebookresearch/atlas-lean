/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.RefinedVerifierSignalReplyGain
public meta import MathlibExt.Complexity.RefinedVerifierSignalReplyGain

local notation "scoreAt" => Equiv.symm (Equiv.boolArrowEquivProd Nat)
#guard scoreAt (7,3) false + scoreAt (2,9) true == 16
#guard max (7+2) (3+9) == 12
#guard min ((7-3)+(2-9)) ((3-7)+(9-2)) == 4
