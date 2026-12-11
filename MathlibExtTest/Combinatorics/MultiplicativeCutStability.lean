/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.MultiplicativeCutStability
import Mathlib.Tactic

/-! # Robust weighted cuts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37 and Computational Problem 2.38, p. 31. Vadhan defines the unweighted cut objective and asks for a largest cut. Interval perturbations of edge weights and the stability certificate are derived here. -/

open MathlibExt.Combinatorics.MultiplicativeCutStability Finset
namespace MultiplicativeCutStabilityTest

-- The triangle has weights 2,3,6. Cutting the last two is robust up through factor 3/2,
-- when a competing cut ties; at factor 2 the same competitor strictly wins.
private def left : Fin 3 → Fin 3 := ![0,1,2]
private def right : Fin 3 → Fin 3 := ![1,2,0]
private def c : Fin 3 → Bool := ![false,false,true]
private def d : Fin 3 → Bool := ![false,true,true]
private def S := crossing left right c
private def T := crossing left right d
private def w : Fin 3 → ℝ := ![2,3,6]
example : S = {1,2} ∧ T = {0,2} := by decide +kernel
example : (∑ i ∈ S, stress S w (3/2) i) = ∑ i ∈ T, stress S w (3/2) i := by
  have s : S = {1,2} := by decide +kernel
  have t : T = {0,2} := by decide +kernel
  norm_num [s,t,stress,w,Finset.sum_insert]
example : (∑ i ∈ S, stress S w 2 i) < ∑ i ∈ T, stress S w 2 i := by
  have s : S = {1,2} := by decide +kernel
  have t : T = {0,2} := by decide +kernel
  norm_num [s,t,stress,w,Finset.sum_insert]
end MultiplicativeCutStabilityTest
