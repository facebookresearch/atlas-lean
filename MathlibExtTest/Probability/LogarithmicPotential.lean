/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Probability.LogarithmicPotential

open MeasureTheory WantedExt.Probability.LogarithmicPotential

-- The potential of the zero measure is `0 - 0 = 0`.
example (z : ℂ) : logarithmicPotential 0 z = 0 := by
  simp [logarithmicPotential]
