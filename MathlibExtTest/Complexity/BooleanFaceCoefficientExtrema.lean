/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BooleanFaceCoefficientExtrema
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (f c : Finset (Fin 3) → ℤ) (bits : ∀ R, f R=0 ∨ f R=1)
    (rep : ∀ R, f R=∑ T∈R.powerset,c T) : c univ ≤ 4 := by
  have h := (boolean_face_coefficient_extrema f c bits rep univ univ_nonempty).2.1
  norm_num at h ⊢; exact h
