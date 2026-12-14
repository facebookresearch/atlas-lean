/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Algebra.IntegerCircleChabauty.Fibers
import Mathlib.Tactic

open Filter Set Function Topology Topology.IntegerCircleChabauty
open scoped OnePoint Topology
open MathlibExt.Topology.ChabautySpaceConnectedRealSubgroupKourovka8Problem61Wanted

namespace IntegerCircleChabautyTest

attribute [local instance] chabautyTopology

example : label 0 = ∞ := zero_read

example : label 1 = (0 : ℕ) := succ_read 0

example : integerChart ∞ = multiples 0 := integer_read 0

example : circleChart ∞ = roots 0 := circle_read 0

example (n : ℕ) : dual (multiples n) = roots n := dual_read n

example (n : ℕ) (h : 0 < n) : Nat.card (group (roots n)) = n := size_roots h

example (n : ℕ) (x : UnitAddCircle) : x ∈ group (dual (multiples n)) ↔ n • x = 0 := by
  rw [dual_read, rmem]

example : (12 : ℤ) ∈ group (multiples 4) := (imem ..).mpr (by decide)

example : group (roots 6) ≤ group (roots 18) := roots_le.mpr (by decide)

example : intJoin (multiples 6, multiples 10) = multiples 2 := by rw [int_join]; rfl

example : intMeet (multiples 6, multiples 10) = multiples 30 := by rw [int_meet]; rfl

example : circleMeet (roots 6, roots 10) = roots 2 := by rw [circle_meet]; rfl

example : circleJoin (roots 6, roots 10) = roots 30 := by rw [circle_join]; rfl

example : ((multiples 0, multiples 12), multiples 4) ∈ closure (positiveGraph multiples intJoin) :=
  (integer_gcd ..).mpr (by norm_num [permitted])

example : ((roots 0, roots 12), roots 5) ∉ closure (positiveGraph roots circleMeet) := by
  rw [circle_gcd]; norm_num [permitted]

example (c : ℕ) : Realized Nat.gcd 0 0 c := (gcd_fibers ..).2.mpr (by simp [permitted])

example : Continuous intMeet := subgroup_loci.1

example : Continuous circleJoin := subgroup_loci.2.1

example : ContinuousAt intJoin (multiples 0, multiples 1) :=
  ((subgroup_loci.2.2 0 1).1).mpr (by simp)

example : ¬ ContinuousAt circleMeet (roots 0, roots 12) := by rw [(subgroup_loci.2.2 0 12).2]; simp

example : ¬ ContinuousAt intJoin (multiples 0, multiples 0) := by
  rw [(subgroup_loci.2.2 0 0).1]; simp

example : ((roots 0, roots 12), roots 0) ∈ closure (positiveGraph roots circleJoin) :=
  ((lcm_fibers 0 12 0).2).mpr (by decide)

end IntegerCircleChabautyTest
