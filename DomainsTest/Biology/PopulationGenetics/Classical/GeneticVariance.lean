/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Classical.GeneticVariance

open WantedExt.Biology.GeneticVarianceWanted

-- The selection coefficient depends only on the negative log-fitness `x`.
example (x z z' : ℝ) : selectionCoefficient (x, z) = selectionCoefficient (x, z') :=
  rfl

-- A neutral mutation (`x = 0`) has selection coefficient `0`.
example (z : ℝ) : selectionCoefficient (0, z) = 0 := by
  simp [selectionCoefficient]
