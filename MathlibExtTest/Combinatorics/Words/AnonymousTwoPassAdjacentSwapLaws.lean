/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.AnonymousTwoPassAdjacentSwapLaws
public meta import MathlibExt.Combinatorics.Words.AnonymousTwoPassAdjacentSwapLaws

import Mathlib.Tactic
open SwapReturn Finset
private def p : Fin 3 → ℚ := ![1/2,1/3,1/6]
private def q : Fin 3 → ℚ := ![1/3,1/3,1/3]
example : meter p q {0,2}=meter q p {0,2} := by
  norm_num [meter,p,q,sum_pair,Fin.reduceFinMk]
example : swap (fun i => decide (i=0)) 0 1=true := by decide
