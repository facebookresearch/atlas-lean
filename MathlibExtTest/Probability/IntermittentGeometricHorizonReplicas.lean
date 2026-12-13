/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.IntermittentGeometricHorizonReplicas
import Mathlib.Tactic

/-! # Intermittently shared geometric walk horizons

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, p. 36. Vadhan describes iterating a walk. Independent geometric stopping and a sometimes synchronized pair of replicas are added here. -/

namespace IntermittentGeometricHorizonReplicasTest
open MathlibExt.Probability.IntermittentGeometricHorizonReplicas

example : (scan 1 1 (1/2) (1/2)).2 = 4/7 ∧ (scan 1 0 (1/2) (1/2)).2 = 4/9 := by
  norm_num [scan]

end IntermittentGeometricHorizonReplicasTest
