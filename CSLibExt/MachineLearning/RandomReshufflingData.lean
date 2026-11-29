/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Data returned by random reshuffling

This record separates the shape of the output from the algorithm that computes it.
-/

public section

namespace Cslib.MachineLearning

/-- **Random reshuffling output data.** For `n` labels, dimension `d` and `T` epochs, this record
packages a scalar objective, an epoch trace function on prescribed starts and permutations,
and a probability mass function on triples of order histories, epoch starts (including the
final point), and within-epoch prefix traces. The fields impose no equations on these data. -/
structure RandomReshufflingData (n d T : ℕ) where
  /-- The scalar objective on `Fin d → ℝ`. -/
  objective : (Fin d → ℝ) → ℝ
  /-- The trace from a prescribed start and order, indexed by the number of steps taken. -/
  epoch : (Fin d → ℝ) → Equiv.Perm (Fin n) → Fin (n + 1) → (Fin d → ℝ)
  /-- Joint law of the orders, the `T + 1` epoch starts, and the `T` within-epoch traces. -/
  law : PMF ((Fin T → Equiv.Perm (Fin n)) × (Fin (T + 1) → Fin d → ℝ) ×
    (Fin T → Fin (n + 1) → Fin d → ℝ))

end Cslib.MachineLearning
