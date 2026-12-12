/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.MinimaxTimeoutDefaultCoin
public meta import MathlibExt.Complexity.MinimaxTimeoutDefaultCoin

import Mathlib.Tactic.NormNum
open TimeoutCoin
example : bias 0 0 (1/2) (1/4)=1/3 := by norm_num [bias]
example : risk 0 0 (1/2) (1/4) (1/3)=1/6 := by norm_num [risk]
example : bias (1/2) 0 0 (1/4)=0 := by norm_num [bias]
