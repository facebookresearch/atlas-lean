/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.FrontPromotionEditDistance
public meta import MathlibExt.Combinatorics.Words.FrontPromotionEditDistance

open FrontPromotion
example : Within [0,1,0] 1 [0,0,1] := Within.more Within.start (Move.pick [0,1] 0 [])
example : ¬Within [0,1,1] 1 [1,1,0] := by rw [budget]; decide
