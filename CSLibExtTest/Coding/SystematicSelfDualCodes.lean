/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.SystematicSelfDualCodes
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

namespace SystematicSelfDualTest
open Cslib.CodingTheory Cslib.CodingTheory.SystematicSelfDual LinearCode Matrix Module

-- A genuine intermediate hull: (u,v) encodes to (u,v,u,0), and the hull has dimension one.
private def A : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1,0;0,0]
private abbrev C := ofGenerator (fromCols (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) A)
example : finrank (ZMod 2) (C ⊓ dual C : LinearCode (ZMod 2) (Fin 2 ⊕ Fin 2)) = 1 := by
  have he : (1 + A * Aᵀ) = diagonal ![(0 : ZMod 2), 1] := by decide +kernel
  have h := hull_dimension A
  dsimp only at h
  rw [he, rank_diagonal] at h
  have hr : (diagonal ![(0 : ZMod 2), 1]).rank = 1 := by
    rw [rank_diagonal]; decide +kernel
  rw [rank_diagonal] at hr
  rw [hr, Fintype.card_fin] at h
  change finrank (ZMod 2) ↥(C ⊓ dual C) + 1 = 2 at h
  omega

-- The binary diagonal passes; in odd characteristic a rescaled diagonal can pass even when
-- the unscaled one fails. At p=5, the square of 2 equals -1.
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private def scalar (u : ZMod 5) : Matrix (Fin 1) (Fin 1) (ZMod 5) := fun _ _ ↦ u
example : let good := ofGenerator (fromCols (1 : Matrix (Fin 1) (Fin 1) (ZMod 5)) (scalar 2))
    let bad := ofGenerator (fromCols (1 : Matrix (Fin 1) (Fin 1) (ZMod 5)) (scalar 1))
    good = dual good ∧ bad ≠ dual bad := by
  refine ⟨(self_dual_iff _).2 (by decide +kernel), fun h ↦ ?_⟩
  have hbad := (self_dual_iff (scalar 1)).1 h
  exact (by decide +kernel : ¬ scalar 1 * (scalar 1)ᵀ = -1) hbad

example : let C := ofGenerator (fromCols (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 1)
    C = dual C ∧ ∀ v, v ∈ C ↔ ∀ i, v (Sum.inl i) = v (Sum.inr i) := repeated_blocks

end SystematicSelfDualTest
