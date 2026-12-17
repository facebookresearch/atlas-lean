/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.CommunicationComplexity.InnerProductEquality
import Mathlib.Tactic.NormNum

namespace MathlibExt.Computability.CommunicationComplexity

-- Even length zero uses the advertised two-message tree; its only output is true.
example : ((eqInnerProductProtocol 0).run 0).transcript (fun _ => false) (fun _ => false) =
    [false, true] := by
  simp [transcript_eqInnerProductProtocol, innerProductBit, Discrepancy.innerProduct, dotProduct]

-- On distinct one-bit inputs the all-zero mask causes a collision.
example : ((eqInnerProductProtocol 1).run 0).transcript (fun _ => true) (fun _ => false) =
    [false, true] := by
  simp [transcript_eqInnerProductProtocol, innerProductBit, Discrepancy.innerProduct]

-- With the nonzero one-bit mask, Alice sends true and Bob sends false.
example : ((eqInnerProductProtocol 1).run 1).transcript (fun _ => true) (fun _ => false) =
    [true, false] := by
  norm_num [transcript_eqInnerProductProtocol, innerProductBit,
    Discrepancy.innerProduct, dotProduct]

example : (eqInnerProductProtocol 1).errorProb (eqFn 1) (fun _ => true) (fun _ => false) = 1 / 2 :=
  errorProb_eqInnerProductProtocol_of_ne fun h => (by decide : true ≠ false) (congrFun h 0)

end MathlibExt.Computability.CommunicationComplexity
