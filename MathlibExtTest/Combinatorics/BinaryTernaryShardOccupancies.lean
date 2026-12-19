/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BinaryTernaryShardOccupancies
import Mathlib.Tactic

/-! # Load recovery from distinct shard counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static bucket hashing, p. 67. Vadhan describes collisions in static hashing. The joint binary and ternary refinement observations and their inverse are derived here. -/

namespace BinaryTernaryShardOccupanciesTest
open MathlibExt.Combinatorics.BinaryTernaryShardOccupancies

example : (curves 1 (Polynomial.X^2)).1.eval (1/2) = 3/2 ∧
    (curves 1 (Polynomial.X^2)).2.eval (1/3) = 5/3 := by norm_num [curves,Polynomial.eval_comp]

end BinaryTernaryShardOccupanciesTest
