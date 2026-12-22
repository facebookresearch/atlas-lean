/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OddBalancedEdgeCollisionDefect
import Mathlib.Tactic

/-! # An odd obstruction for collisions of unoriented darts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2, collision probability, p. 180. Vadhan considers equality of independent samples. Forgetting the orientation of a dart and extremizing over balanced supports are separate constraints. -/

namespace OddBalancedEdgeCollisionDefectTest
open MathlibExt.Combinatorics.OddBalancedEdgeCollisionDefect

example : score ({(0,1),(1,2),(2,0)} : Finset (Fin 3 × Fin 3)) = 3 := by decide

end OddBalancedEdgeCollisionDefectTest
