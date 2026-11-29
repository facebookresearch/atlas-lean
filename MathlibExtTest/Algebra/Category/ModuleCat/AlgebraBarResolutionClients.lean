/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: @toskua -/

module

public import MathlibExt.Algebra.Category.ModuleCat.AlgebraBarResolution
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# A bar resolution over a noncommutative torsion algebra

The regular module of two-by-two matrices over `ZMod 6` is an integral torsion module.
Scalar extension and the adjunction bar use its genuine matrix multiplication. The two
off-diagonal matrix units do not commute, and the augmentation sends their tensor to a
nonzero diagonal unit. Its quasi-isomorphism needs no freeness of the ground module.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct ModuleCat.Algebra Simplicial

namespace AlgebraBarResolutionClients

abbrev A := Matrix (Fin 2) (Fin 2) (ZMod 6)
abbrev Y : ModuleCat A := ModuleCat.of A A
abbrev GY : ModuleCat ℤ := (ModuleCat.restrictScalars (algebraMap ℤ A)).obj Y

def e12 : A := Matrix.single 0 1 1
def e21 : A := Matrix.single 1 0 1

local instance : Nontrivial A where
  exists_pair_ne := ⟨0, Matrix.single 0 0 1, fun h =>
    (by decide : (0 : ZMod 6) ≠ 1)
      (by simpa [Matrix.single] using congrArg (fun z : A => z 0 0) h)⟩

theorem product_forward : e12 * e21 = Matrix.single 0 0 1 := by
  simp [e12, e21]

theorem product_reverse : e21 * e12 = Matrix.single 1 1 1 := by
  simp [e12, e21]

theorem multiplication_not_commutative : e12 * e21 ≠ e21 * e12 := by
  intro h
  have h00 := congrArg (fun z : A => z 0 0) h
  rw [product_forward, product_reverse] at h00
  exact (by decide : (1 : ZMod 6) ≠ 0) (by simpa [Matrix.single] using h00)

theorem ground_six_smul (y : GY) : (6 : ℤ) • y = 0 := by
  have h6 : ∀ x : ZMod 6, (6 : ℤ) • x = 0 := by decide
  apply Matrix.ext
  intro i j
  let ev : GY →+ ZMod 6 :=
    { toFun := fun z => (show A from z) i j
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev ((6 : ℤ) • y) = 0
  rw [map_zsmul]
  exact h6 (ev y)

theorem ground_not_free : ¬ Module.Free ℤ GY := by
  intro h
  letI : Nontrivial GY := inferInstanceAs (Nontrivial A)
  letI : Module.Free ℤ GY := h
  let b := Module.Free.chooseBasis ℤ GY
  let i := b.index_nonempty.some
  have hv : b.sumCoords (b i) = (1 : ℤ) := b.sumCoords_self_apply i
  have hs : b.sumCoords ((6 : ℤ) • b i) = (6 : ℤ) • b.sumCoords (b i) :=
    b.sumCoords.map_smul (6 : ℤ) (b i)
  have ht := congrArg b.sumCoords (ground_six_smul (b i))
  have h6 : (6 : ℤ) = 0 := by
    calc
      (6 : ℤ) = (6 : ℤ) • (1 : ℤ) :=
        ((smul_eq_mul (6 : ℤ) (1 : ℤ)).trans (mul_one (6 : ℤ))).symm
      _ = (6 : ℤ) • b.sumCoords (b i) := congrArg (fun x : ℤ => (6 : ℤ) • x) hv.symm
      _ = b.sumCoords ((6 : ℤ) • b i) := hs.symm
      _ = b.sumCoords (0 : GY) := ht
      _ = 0 := b.sumCoords.map_zero
  norm_num at h6

example :
    ((ModuleCat.AlgebraTensor.adjunction ℤ A).unit.app GY).hom e12 =
      (1 : A) ⊗ₜ[ℤ] (show GY from e12) :=
  ModuleCat.AlgebraTensor.adjunction_unit_apply ℤ A GY e12

example :
    ((ModuleCat.AlgebraTensor.adjunction ℤ A).counit.app Y).hom
      (e12 ⊗ₜ[ℤ] (show GY from e21)) = e12 * e21 := by
  simpa only [smul_eq_mul] using
    (ModuleCat.AlgebraTensor.adjunction_counit_tmul ℤ A Y e12 e21)

theorem augmentation_value :
    (ModuleCat.AlgebraBar.augmentation ℤ A Y).f 0
      (e12 ⊗ₜ[ℤ] (show GY from e21)) = Matrix.single 0 0 1 := by
  rw [ModuleCat.AlgebraBar.augmentation_f_zero]
  simpa only [CategoryTheory.Functor.id_obj, ChainComplex.single₀_obj_zero,
    ModuleCat.Hom.hom, smul_eq_mul, product_forward] using!
    (ModuleCat.AlgebraTensor.adjunction_counit_tmul ℤ A Y e12 e21)

theorem augmentation_nonzero : (ModuleCat.AlgebraBar.augmentation ℤ A Y).f 0 ≠ 0 := by
  intro h
  have hv := augmentation_value
  rw [h] at hv
  change (0 : A) = Matrix.single 0 0 1 at hv
  have h00 := congrArg (fun z : A => z 0 0) hv
  exact (by decide : (1 : ZMod 6) ≠ 0) (by simpa [Matrix.single] using h00.symm)

example : QuasiIso (ModuleCat.AlgebraBar.augmentation ℤ A Y) :=
  ModuleCat.AlgebraBar.augmentation_quasiIso ℤ A Y

example : IsIso (HomologicalComplex.homologyMap
    (ModuleCat.AlgebraBar.augmentation ℤ A Y) 0) := by
  have : QuasiIso (ModuleCat.AlgebraBar.augmentation ℤ A Y) :=
    ModuleCat.AlgebraBar.augmentation_quasiIso ℤ A Y
  infer_instance

example :
    (ModuleCat.AlgebraBar.forgottenExtra ℤ A Y).s' ≫
      (ModuleCat.AlgebraBar.forgotten ℤ A Y).hom.app (Opposite.op ⦋0⦌) = 𝟙 _ :=
  (ModuleCat.AlgebraBar.forgottenExtra ℤ A Y).s'_comp_ε

end AlgebraBarResolutionClients
