/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SQUniversalShared
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

namespace SQUniversalSharedTest

open MathlibExt.GroupTheory.SQUniversalShared

/-- A trivial group is not SQ-universal: its only quotient is trivial, and a trivial group contains
no copy of the nontrivial group of permutations of two points. -/
example : ¬ IsSQUniversal (Equiv.Perm (Fin 1)) := by
  intro h
  obtain ⟨Q, _, q, hq, f, hf⟩ := h (Equiv.Perm (Fin 2))
  have hsub : ∀ a b : Q, a = b := by
    intro a b
    obtain ⟨x, rfl⟩ := hq a
    obtain ⟨y, rfl⟩ := hq b
    rw [Subsingleton.elim x y]
  exact absurd (hf (hsub (f (Equiv.swap 0 1)) (f 1))) (by decide)

end SQUniversalSharedTest
