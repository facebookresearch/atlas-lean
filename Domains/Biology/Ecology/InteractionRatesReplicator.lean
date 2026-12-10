/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Matrix.RowCol

/-!
# Focal-game fertility in replicator dynamics from interaction rates

The expected offspring of a focal game, weighted by survival against each pure opponent.
-/

@[expose] public section

namespace WantedExt.Biology.InteractionRatesReplicatorWanted

/-- Expected focal-game offspring, weighted by survival against each pure opponent.
Here `W i j` denotes `W_i(e_j)` and `Pi.single j 1` is the pure strategy `e_j`. -/
def focalFertility {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : (ι → ℝ) → ι → ℝ) (W : Matrix ι ι ℝ) (q : ι → ℝ) : ι → ℝ :=
  fun i => ∑ j, q j * s (Pi.single j 1) i * W i j

end WantedExt.Biology.InteractionRatesReplicatorWanted
