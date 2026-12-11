/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoPartitionAveragingComponents
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Matrix

example {X A B : Type*} [Fintype X] [DecidableEq A] [DecidableEq B]
    (a : X → A) (b : X → B) (p : X → ℝ) (hp : ∀ x, 0 < p x) (x y : X)
    (disjoint : ∀ z,a z≠a x ∨ b z≠b y) :
    let U := fun x => ∑ z∈univ.filter (fun z => a z=a x),p z
    let V := fun x => ∑ z∈univ.filter (fun z => b z=b x),p z
    let P : Matrix X X ℝ := fun x z => if a x=a z then p z/U x else 0
    let Q : Matrix X X ℝ := fun x z => if b x=b z then p z/V x else 0
    (P*Q) x y=0 := by
  intro U V P Q
  rw [(two_partition_averaging_components a b p hp).1 x y]
  have none z : ¬(a z=a x ∧ b z=b y) := fun h => (disjoint z).elim (· h.1) (· h.2)
  simp [none]
