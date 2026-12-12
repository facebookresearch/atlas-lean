/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PolygonalDiscriminant
import Mathlib.Tactic

-- 2 gives the square discriminant 49 for pentagons, but its positive root has the wrong residue.
example : ¬ ∃ m : ℕ, Nat.polygonalNumber 5 m = 2 := by
  rw [Nat.exists_polygonalNumber_eq_iff_discriminant (by decide) (by decide)]
  rintro ⟨R, h₀, he, hd⟩
  norm_num at he hd
  have : R = 7 := by nlinarith [sq_nonneg (R - 7)]
  omega

-- The negative value of s−4 for triangles is retained, not truncated to zero.
example : ∃ m : ℕ, Nat.polygonalNumber 3 m = 15 := by
  apply (Nat.exists_polygonalNumber_eq_iff_discriminant (by decide) (by decide)).mpr
  exact ⟨11, by decide, by decide, by decide⟩
