/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.LevIteratedSumsetGrowth
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-! # Periodic projections and sharp increments for iterated sumsets -/

namespace MathlibExtTest.LevIteratedSumsetGrowth

open Finset MetaMathlibExt
open scoped Pointwise

private def A : Finset ℤ := {0, 1, 4, 5, 8}

-- The projected double sumset has period four and only six residues. Nevertheless the
-- integer double sumset has seven more elements than A, exactly the asserted bound.
example : (2 • A).image (Int.castAddHom (ZMod 8)) = {0, 1, 2, 4, 5, 6} := by decide
example : (2 • A).card = A.card + 7 := by decide

-- With three or more summands, the diameter rather than h(k−2)+1 supplies the bound.
example (h : ℕ) (hh : 3 ≤ h) : ((h - 1) • A).card + 8 ≤ (h • A).card := by
  have h0 : (0 : ℤ) ∈ A := by decide
  have pos : ∀ x ∈ A, 0 ≤ x := by simp [A]
  have lower := lev_nsmul_card_ge A (by decide) h0 pos (by decide) h (by omega)
  have max_eq : A.max' ⟨0, by decide⟩ = 8 := by decide
  rw [max_eq, show A.card = 5 by decide] at lower
  have cut : min (8 : ℤ) ((h : ℤ) * (5 - 2) + 1) = 8 := min_eq_left (by omega)
  omega

-- The diameter branch is attained too: the third addition adds exactly three sums.
example : (3 • ({0, 2, 3} : Finset ℤ)).card = (2 • ({0, 2, 3} : Finset ℤ)).card + 3 := by decide

-- Without gcd normalization the increment can be two where the theorem demands three.
example : (2 • ({0, 2, 4} : Finset ℤ)).card = 5 := by decide

end MathlibExtTest.LevIteratedSumsetGrowth
