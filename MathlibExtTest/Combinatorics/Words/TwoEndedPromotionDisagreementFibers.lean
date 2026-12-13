/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.TwoEndedPromotionDisagreementFibers
public meta import MathlibExt.Combinatorics.Words.TwoEndedPromotionDisagreementFibers

open EndShift
-- Move the unique hidden return while keeping departures at edges zero and three.
example : ∀ i : Fin 5,bills (fun j => decide (j=1 ∨ j=4)) 4 i=
    bills (fun j => decide (j=1 ∨ j=2 ∨ j=4)) 4 i := by decide
