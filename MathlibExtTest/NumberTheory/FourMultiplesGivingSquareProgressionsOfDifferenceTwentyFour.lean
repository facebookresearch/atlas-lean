/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FourMultiplesGivingSquareProgressionsOfDifferenceTwentyFour

open MetaMathlibExt WeierstrassCurve.Affine

example : WeierstrassCurve.Affine.Nonsingular (⟨0,0,0,-576,0⟩ : WeierstrassCurve ℚ) 25 (-35) := by
  obtain ⟨h,_⟩ := four_multiples_giving_square_progressions_of_difference_twenty_four
  exact h 1
