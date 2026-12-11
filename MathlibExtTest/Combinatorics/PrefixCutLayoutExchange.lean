/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PrefixCutLayoutExchange
import Mathlib.Tactic

/-! # Adjacent exchanges in prefix cut layouts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37 and Computational Problem 2.38, p. 31. Vadhan defines cut size and asks for one largest cut. The order cost here sums all prefix cuts and admits signed weights; the local exchange identity is not a maximum-cut approximation. -/

open MathlibExt.Combinatorics.PrefixCutLayoutExchange
namespace PrefixCutLayoutExchangeTest
-- Moving the center of a two-leaf path ahead of both leaves charges an extra prefix crossing.
private def l (_ : Bool) : Fin 3 := 0
private def r (b : Bool) : Fin 3 := if b then 1 else 2
example : cost l r (fun _ ↦ 1) ∅ [0,1,2]=3 ∧ cost l r (fun _ ↦ 1) ∅ [1,0,2]=2 := by
  simp only [cost,boundary,Fintype.sum_bool]
  norm_num [l,r]
end PrefixCutLayoutExchangeTest
