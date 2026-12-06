/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExtTest.Algebra.Homology.MixedComplex.SignedHomotopyValueTests
import MathlibExt.Algebra.Homology.MixedComplex.Homotopy.MapFunctor
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Module.ULift
import Mathlib.Tactic.NormNum

/-!
# Mixed homotopy with a nonflat coefficient

The coefficient is ZMod 3 as an integer module. Its tensor unit is nonzero,
while tensoring the injective integer map 3 destroys injectivity.

The actual tensor homotopy retains both opposite-sign nonzero composites.
Its mixed equivalence still induces the Connes and SBI isomorphisms because
homotopies are preserved by the additive tensor functor.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open MathlibExtTest.SignedMixedHomotopy

namespace MathlibExtTest.NonflatMixedHomotopy

local notation "V" => ModuleCat.of ℤ (ℤ × ℤ)

@[implicit_reducible]
def L : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 3)

@[implicit_reducible]
def F : ModuleCat ℤ ⥤ ModuleCat ℤ := (ModuleCat.tensorBifunctorAt ℤ).obj L

@[implicit_reducible]
def tensorModel := F.mapMixedComplex.obj model

@[implicit_reducible]
def tensorHomotopy := mixedHomotopy.map F

@[implicit_reducible]
def tensorEquivalence := equivalence.map F

@[implicit_reducible]
def e₁ : F.obj V := (1 : ZMod 3) ⊗ₜ[ℤ] ((1, 0) : ℤ × ℤ)

@[implicit_reducible]
def e₂ : F.obj V := (1 : ZMod 3) ⊗ₜ[ℤ] ((0, 1) : ℤ × ℤ)

def read₁ : F.obj V ⟶ L :=
  ModuleCat.ofHom ((TensorProduct.rid ℤ (ZMod 3)).toLinearMap.comp
    (TensorProduct.map LinearMap.id (LinearMap.fst ℤ ℤ ℤ)))

def read₂ : F.obj V ⟶ L :=
  ModuleCat.ofHom ((TensorProduct.rid ℤ (ZMod 3)).toLinearMap.comp
    (TensorProduct.map LinearMap.id (LinearMap.snd ℤ ℤ ℤ)))

theorem read₁_tmul (m : ZMod 3) (x : ℤ × ℤ) :
    read₁.hom (m ⊗ₜ[ℤ] x) = x.1 • m := by
  simp [read₁, TensorProduct.map_tmul]

theorem read₂_tmul (m : ZMod 3) (x : ℤ × ℤ) :
    read₂.hom (m ⊗ₜ[ℤ] x) = x.2 • m := by
  simp [read₂, TensorProduct.map_tmul]

theorem mapped_B_tmul (n : ℕ) (m : ZMod 3) (x : ℤ × ℤ) :
    (tensorModel.B n).hom (m ⊗ₜ[ℤ] x) = m ⊗ₜ[ℤ] (model.B n).hom x := by
  change TensorProduct.map LinearMap.id (model.B n).hom (m ⊗ₜ[ℤ] x) = _
  exact TensorProduct.map_tmul _ _ _ _

theorem first_homotopy_value :
    (tensorHomotopy.underlying.hom 0 1).hom e₁ = e₁ := by
  simpa only [tensorHomotopy, F, e₁, mixedHomotopy, chainHomotopy, family, b, P] using
    mixedHomotopy.tensor_hom_tmul L 0 1 (1 : ZMod 3) ((1, 0) : ℤ × ℤ)

theorem second_homotopy_value :
    (tensorHomotopy.underlying.hom 1 2).hom e₂ = e₂ := by
  simpa only [tensorHomotopy, F, e₂, mixedHomotopy, chainHomotopy, family, b, Q] using
    mixedHomotopy.tensor_hom_tmul L 1 2 (1 : ZMod 3) ((0, 1) : ℤ × ℤ)

def coefficientFirst : L ⟶ F.obj V :=
  ModuleCat.ofHom ((TensorProduct.mk ℤ (ZMod 3) (ℤ × ℤ)).flip ((1, 0) : ℤ × ℤ))

theorem actualTensorConnesHomotopy_value :
    coefficientFirst ≫ tensorModel.connesSummandι 1 0 1 2 rfl rfl ≫
        tensorHomotopy.connesTotal.hom 2 3 ≫
          tensorModel.connesSummandπ 1 1 2 3 rfl = coefficientFirst := by
  rw [tensorHomotopy.connesSummandι_hom_assoc 1 0 1 2 rfl rfl,
    tensorModel.connesSummandι_π, Category.comp_id]
  ext m
  simpa only [tensorHomotopy, F, coefficientFirst, mixedHomotopy,
    chainHomotopy, family, b, P] using
    mixedHomotopy.tensor_hom_tmul L 0 1 m ((1, 0) : ℤ × ℤ)

example : read₁.hom e₁ = (1 : ZMod 3) := by simp [e₁, read₁_tmul]
example : read₂.hom e₂ = (1 : ZMod 3) := by simp [e₂, read₂_tmul]

example : e₁ ≠ 0 := by
  intro hz
  have hv := congrArg read₁.hom hz
  simp [e₁, read₁_tmul] at hv

example : e₂ ≠ 0 := by
  intro hz
  have hv := congrArg read₂.hom hz
  simp [e₂, read₂_tmul] at hv

example : read₁.hom
    ((coefficientFirst ≫ tensorModel.connesSummandι 1 0 1 2 rfl rfl ≫
      tensorHomotopy.connesTotal.hom 2 3 ≫
        tensorModel.connesSummandπ 1 1 2 3 rfl).hom (1 : ZMod 3)) = 1 := by
  rw [actualTensorConnesHomotopy_value]
  simp [coefficientFirst, read₁_tmul]

example : (tensorModel.B 0).hom e₁ = e₂ := by
  rw [mapped_B_tmul]
  rfl

theorem negative_composite_value : read₂.hom
    (((tensorHomotopy.underlying.hom 0 1) ≫ tensorModel.B 1).hom e₁) = 2 := by
  rw [ModuleCat.comp_apply, first_homotopy_value, mapped_B_tmul, read₂_tmul]
  norm_num [e₁, model, mixedB, N]

theorem positive_composite_value : read₂.hom
    ((tensorModel.B 0 ≫ tensorHomotopy.underlying.hom 1 2).hom e₁) = 1 := by
  rw [ModuleCat.comp_apply, mapped_B_tmul]
  change read₂.hom ((tensorHomotopy.underlying.hom 1 2).hom e₂) = 1
  rw [second_homotopy_value]
  simp [e₂, read₂_tmul]

example : read₂.hom
    (((tensorHomotopy.underlying.hom 0 1) ≫ tensorModel.B 1 -
      tensorModel.B 0 ≫ tensorHomotopy.underlying.hom 1 2).hom e₁) = 1 := by
  change read₂.hom
    (((tensorHomotopy.underlying.hom 0 1) ≫ tensorModel.B 1).hom e₁ -
      (tensorModel.B 0 ≫ tensorHomotopy.underlying.hom 1 2).hom e₁) = 1
  rw [map_sub, negative_composite_value, positive_composite_value]
  norm_num

def coefficientTwice : L ⟶ L := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)

example :
    read₁.hom
      (((((ModuleCat.tensorBifunctorAt ℤ).map coefficientTwice).mapMixedComplex.app
        model).underlying.f 0).hom e₁) = 2 := by
  change read₁.hom (TensorProduct.map coefficientTwice.hom LinearMap.id e₁) = 2
  rw [TensorProduct.map_tmul, read₁_tmul]
  norm_num [coefficientTwice, e₁]

example :
    (((ModuleCat.tensorBifunctorAt ℤ).map coefficientTwice).mapMixedComplex.app
      model).underlying.f 0 ≫ tensorHomotopy.underlying.hom 0 1 =
      tensorHomotopy.underlying.hom 0 1 ≫
        (((ModuleCat.tensorBifunctorAt ℤ).map coefficientTwice).mapMixedComplex.app
          model).underlying.f 1 :=
  mixedHomotopy.tensor_coefficient_naturality coefficientTwice 0 1

def three : ℤ →ₗ[ℤ] ℤ := (3 : ℤ) • LinearMap.id

theorem three_injective : Function.Injective three := by
  intro a b h
  change (3 : ℤ) • a = 3 • b at h
  simp only [zsmul_eq_mul] at h
  exact mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) h

def unitTensor : ZMod 3 ⊗[ℤ] ℤ := (1 : ZMod 3) ⊗ₜ[ℤ] (1 : ℤ)

theorem unitTensor_ne_zero : unitTensor ≠ 0 := by
  intro hz
  have hv := congrArg (TensorProduct.rid ℤ (ZMod 3)) hz
  simp [unitTensor] at hv

theorem tensor_three_kills_unit : (three.lTensor (ZMod 3)) unitTensor = 0 := by
  rw [LinearMap.lTensor_tmul]
  change (1 : ZMod 3) ⊗ₜ[ℤ] (3 : ℤ) = 0
  have h3 : (3 : ℤ) • (1 : ZMod 3) = 0 := by norm_num
  have hs := TensorProduct.smul_tmul (3 : ℤ) (1 : ZMod 3) (1 : ℤ)
  rw [h3, TensorProduct.zero_tmul] at hs
  simpa using hs.symm

example : ¬ Module.Flat ℤ (ZMod 3) := by
  intro h
  haveI : Module.Flat ℤ (ZMod 3) := h
  have hi := Module.Flat.lTensor_preserves_injective_linearMap
    (M := ZMod 3) three three_injective
  have hu := hi (tensor_three_kills_unit.trans (map_zero _).symm)
  exact unitTensor_ne_zero hu

example :
    IsIso ((MixedComplex.connesHomologyFunctor (C := ModuleCat ℤ) 2).map
      (F.mapMixedComplex.map rho)) :=
  (tensorEquivalence.connesHomologyIso 2).isIso_hom

example :
    (MixedComplex.connesSBIDiagramFunctor (C := ModuleCat ℤ)).map
      (F.mapMixedComplex.map rho) =
        𝟙 ((MixedComplex.connesSBIDiagramFunctor (C := ModuleCat ℤ)).obj tensorModel) := by
  have h := tensorHomotopy.sbiMap_eq
  rw [F.mapMixedComplex.map_id model] at h
  exact h.symm.trans
    ((MixedComplex.connesSBIDiagramFunctor (C := ModuleCat ℤ)).map_id tensorModel)

def liftedCoefficient : ModuleCat.{1} ℤ := ModuleCat.of ℤ (ULift.{1} (ZMod 3))

example :
    ((mixedHomotopy.map
      ((ModuleCat.tensorBifunctorAt ℤ).obj liftedCoefficient)).underlying.hom 0 1).hom
      ((ULift.up (1 : ZMod 3)) ⊗ₜ[ℤ] ((1, 0) : ℤ × ℤ)) =
        (ULift.up (1 : ZMod 3)) ⊗ₜ[ℤ] ((1, 0) : ℤ × ℤ) := by
  simpa only [mixedHomotopy, chainHomotopy, family, b, P] using
    mixedHomotopy.tensor_hom_tmul liftedCoefficient 0 1
      (ULift.up (1 : ZMod 3)) ((1, 0) : ℤ × ℤ)

end MathlibExtTest.NonflatMixedHomotopy
