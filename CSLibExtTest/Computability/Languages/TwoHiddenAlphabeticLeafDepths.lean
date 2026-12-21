/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.TwoHiddenAlphabeticLeafDepths
public meta import CSLibExt.Computability.Languages.TwoHiddenAlphabeticLeafDepths

import Mathlib.Tactic
open DepthSwap
-- Swapping the outer widths in [2,1,1] gives the other valid layout [1,1,2].
example : aligned 0 [1,0,0] ∧ aligned 0 [0,0,1] := by norm_num [aligned]
-- A third still-wide intervening leaf eliminates the endpoint exchange despite preserved mass.
example : aligned 0 [2,1,0,0] ∧ ¬aligned 0 [0,1,0,2] := by norm_num [aligned]
