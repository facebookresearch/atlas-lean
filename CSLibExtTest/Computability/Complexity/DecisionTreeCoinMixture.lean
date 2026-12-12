/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.DecisionTreeCoinMixture
public meta import CSLibExt.Computability.Complexity.DecisionTreeCoinMixture

import Mathlib.Tactic
open CoinTree
private def t : Random Nat := .coin (1/3) (by norm_num) (by norm_num) (.leaf true)
  (.ask 0 (.leaf false) (.leaf true))
#guard value (fun _ => false) (fun _ n => n) t 0 == 2/3
#guard value (fun _ => true) (fun b _ => b.toNat) t 0 == 1
