/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SolvableLERFBaumslagSolitarKourovka16Problem2
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

open MathlibExt.GroupTheory.BaumslagSolitar
open MathlibExt.GroupTheory.OneRelatorLocallyEmbeddableFiniteKourovka3Problem15Wanted

-- Both sides of the relator agree at a point with negative coordinates.
example :
    let b : Equiv.Perm (ℤ × ℤ) := Equiv.prodCongr (Equiv.addRight (1 : ℤ)) (Equiv.refl ℤ)
    (stable23 * b ^ 2) (-1, -1) = (2, -1) ∧ (b ^ 3 * stable23) (-1, -1) = (2, -1) := by
  norm_num [pow_succ, Equiv.Perm.mul_apply, Equiv.prodCongr_apply, Equiv.coe_addRight,
    stable23_apply]

-- The two products in the finite-subset obstruction have different values at the origin.
example :
    let b : Equiv.Perm (ℤ × ℤ) := Equiv.prodCongr (Equiv.addRight (1 : ℤ)) (Equiv.refl ℤ)
    let c := stable23 * b * stable23⁻¹
    (c * b) (0, 0) = (3, 0) ∧ (b * c) (0, 0) = (2, 0) := by
  norm_num [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.prodCongr_apply, Equiv.coe_addRight,
    stable23_apply, stable23_symm_apply]

-- In a concrete finite model (negation and translation on ℤ/5ℤ), compute both sides
-- of the relator and both conjugate products at 2 without the obstruction theorem.
example :
    let a : Equiv.Perm (ZMod 5) := ⟨fun x ↦ -x, fun x ↦ -x,
      fun x ↦ neg_neg x, fun x ↦ neg_neg x⟩
    let b := Equiv.addRight (1 : ZMod 5)
    let c := a * b * a⁻¹
    (a * b ^ 2) 2 = 1 ∧ (b ^ 3 * a) 2 = 1 ∧ (c * b) 2 = 2 ∧ (b * c) 2 = 2 := by
  decide

example : ¬ oneRelatorGroupsLocallyEmbeddable :=
  oneRelatorGroupsLocallyEmbeddable_refuted
