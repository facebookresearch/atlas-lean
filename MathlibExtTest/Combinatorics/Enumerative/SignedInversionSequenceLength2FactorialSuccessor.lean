/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2FactorialSuccessor

/-! # Tests for the eight signed-pattern factorial-successor counts -/

namespace MetaMathlibExt

-- The empty sequence is admitted even by the class that forbids every pair of bars.
example : signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩} 0 = 1 :=
  (signedInvAvoidCount_eq_factorial_succ 0).1.trans (by decide)

-- Both variants that allow barred zeros only.
example :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, false, true⟩} 2 = 6 ∧
    signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.lt, false, true⟩} 2 = 6 := by
  have h := signedInvAvoidCount_eq_factorial_succ 2
  exact ⟨h.2.2.1.trans (by decide), h.2.2.2.1.trans (by decide)⟩

-- Changing the tie direction still gives the same count, without identifying the two classes.
example :
    signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.eq, true, false⟩, ⟨.lt, false, true⟩} 3 = 24 ∧
    signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.eq, false, true⟩, ⟨.lt, false, true⟩} 3 = 24 := by
  have h := signedInvAvoidCount_eq_factorial_succ 3
  exact ⟨h.2.2.2.2.2.2.1.trans (by decide), h.2.2.2.2.2.2.2.trans (by decide)⟩

end MetaMathlibExt
