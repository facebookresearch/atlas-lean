/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HamiltonRationalsAsMinusFiveMinusSix

open MetaMathlibExt

example : Nonempty (QuaternionAlgebra ℚ (-5) 0 (-6) ≃ₐ[ℚ] Quaternion ℚ) := by
  obtain ⟨e,_⟩ := hamilton_rationals_as_minus_five_minus_six
  exact ⟨e⟩
