/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.ParityTaggedRetryRingInverse
public meta import CSLibExt.Algorithms.Lean.Probability.ParityTaggedRetryRingInverse

open RetryParity
-- The even row (3/8, 1/4) and odd row (1/4, 1/8) come from rates (1/2, 1/3) and uniform launches.
private def evenRow (i : Bool) : ℚ := if i then 1/4 else 3/8
private def oddRow (i : Bool) : ℚ := if i then 1/8 else 1/4
private def ratio (i : Bool) := oddRow (!i)/evenRow i
private def invRate (i : Bool) := acc (!·) ratio 2 i/(1-ratio false*ratio true)
#guard invRate false == 2 && invRate true == 3
#guard invRate false*evenRow false-(invRate true-1)*oddRow true == 1/2
