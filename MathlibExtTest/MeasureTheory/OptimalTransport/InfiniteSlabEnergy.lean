/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.OptimalTransport.InfiniteSlabEnergy

open MeasureTheory Set QuadraticTransport

-- Every input has mass one, no atoms and a concrete unit-length support.
example (a : ℝ) :
    (unitSlab a : Measure ℝ) (Icc a (a + 1)) = 1 ∧
      (unitSlab a : Measure ℝ) {a} = 0 := by
  simp [unitSlab, Real.volume_Icc]
