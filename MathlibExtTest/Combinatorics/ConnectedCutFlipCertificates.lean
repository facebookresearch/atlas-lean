/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ConnectedCutFlipCertificates
import Mathlib.Tactic

/-! # Connected flip witnesses for cut improvements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37 and Computational Problem 2.38, pp. 31–32; §3.4.2, Algorithm 3.17, p. 61. Vadhan defines MaxCut and gives a greedy construction. The local move test, including signed weights, and its connected witnesses are proved here. -/

open MathlibExt.Combinatorics.ConnectedCutFlipCertificates Finset WeightedMultiwayCut
namespace ConnectedCutFlipCertificatesTest
-- A move with two isolated pieces improves the cut by correcting one edge of weight 3
-- while sacrificing another of weight 1. Only the positive-gain piece is needed.
private def a : Bool → Fin 4 := fun e ↦ if e then 2 else 0
private def b : Bool → Fin 4 := fun e ↦ if e then 3 else 1
private def w : Bool → ℝ := fun e ↦ if e then 1 else 3
private def c (i : Fin 4) : Bool := decide (i=3)
example : cost a b w (flip c {0,2}) - cost a b w c = 2 ∧
    cost a b w (flip c {0}) - cost a b w c = 3 := by
  norm_num [cost,separation,MathlibExt.Combinatorics.ConnectedCutFlipCertificates.flip,a,b,c,w,Fintype.sum_bool]
end ConnectedCutFlipCertificatesTest
