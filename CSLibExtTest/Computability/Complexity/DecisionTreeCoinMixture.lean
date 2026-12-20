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

/- A two-outcome coin on each side of one query: the compiled list is the Cartesian product. -/
private def t2 : Random Nat := .ask 0
  (.coin (1/2) (by norm_num) (by norm_num) (.leaf false) (.leaf true))
  (.coin (1/3) (by norm_num) (by norm_num) (.leaf true) (.leaf false))
#guard (compile t2).length == 4
#guard (compile t2).map Prod.fst == [1/6, 1/3, 1/6, 1/3]
-- Branch order: the `true` child of each compiled node comes from the `hi` subtree.
#guard (compile t2).map (fun d => d.2.eval (fun _ => true)) == [true, false, true, false]
#guard (compile t2).map (fun d => d.2.eval (fun _ => false)) == [false, false, true, true]
-- A joint answer/count indicator, on both inputs, through the compiled list.
private def ind (b : Bool) (n : Nat) : ℚ := if b && n == 1 then 1 else 0
#guard avg (compile t2) (fun d => observe (fun _ => true) ind d 0) == 1/3
#guard avg (compile t2) (fun d => observe (fun _ => false) ind d 0) == 1/2
#guard value (fun _ => true) ind t2 0 == 1/3
#guard value (fun _ => false) ind t2 0 == 1/2
