/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.UniversalHashing.CollisionBound
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

open Cslib.Algorithms.Lean.UniversalHashing MathlibExt.InformationTheory.UniversalSeedCapacity

-- The affine table over `ZMod 3` is universal on all three seeds.
example : IsUniversalOn (Finset.univ : Finset (ZMod 3))
    (fun s x ↦ Fintype.equivFin (ZMod 3) ((fun (s : ZMod 3) (x : ZMod 3 × ZMod 3) ↦ x.1 + s * x.2)
      s x)) :=
  (isUniversalOn_univ_iff_collisionBound _).mpr ⟨by decide, ⟨0⟩, (affine (F := ZMod 3)).1⟩

-- An empty seed type satisfies the count bound but is not universal on its seeds.
example : CollisionBound (fun (_ : Empty) (_ : Bool) ↦ true) ∧
    ¬ IsUniversalOn (Finset.univ : Finset Empty)
      (fun s x ↦ Fintype.equivFin Bool ((fun (_ : Empty) (_ : Bool) ↦ true) s x)) := by
  refine ⟨fun x z _ ↦ by simp [agreements], fun h ↦ ?_⟩
  exact ((isUniversalOn_univ_iff_collisionBound _).mp h).2.1.elim fun s ↦ s.elim
