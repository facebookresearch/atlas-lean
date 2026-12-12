/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CollisionTriangleFeasibility
import Mathlib.Tactic

/-! # Collision feasibility for three keys

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Definition 3.21, p. 64; §3.5.3, collision example, pp. 66–67. Vadhan defines pairwise independent hash functions. This feasible region allows arbitrary joint hash laws and is proved here. -/

open MathlibExt.Combinatorics.CollisionTriangleFeasibility
namespace CollisionTriangleFeasibilityTest
-- All-distinct is possible on three buckets, while two equal labels give a single-pair shape.
example : shape (0 : Fin 3) 1 2=4 ∧ shape true false true=3 := by decide +kernel
end CollisionTriangleFeasibilityTest
