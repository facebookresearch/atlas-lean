/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.VectorKockLawvere

/-!
# Consumer tests for vector Kock–Lawvere

These examples use arbitrary parameter objects and internal modules, without assuming scalar
Kock–Lawvere or that the category is monoidal closed. The regular-module test separately compares
the vector and scalar conditions.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits MonoidalClosed
open scoped AddMonObj RingObj CommRingObj ModuleObj

universe v u

namespace VectorKockLawvereTest

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [CommRingObj R] {M : C} [ModuleObj R M]
  [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)] [Closed (firstOrderInfinitesimals R)]

local notation "D" => firstOrderInfinitesimals R
local notation "ιD" => firstOrderInfinitesimals.ι R

section NoAxiom

example {T : C} (a b : T ⟶ M) (d : T ⟶ D) :
    lift d (𝟙 T) ≫ uncurry (lift a b ≫ moduleAffineMap M ιD) = a + (d ≫ ιD) • b :=
  lift_comp_uncurry_moduleAffineMap M ιD a b d

example {E : C} [Closed E] (h : E ⟶ D) :
    moduleAffineMap M ιD ≫ (pre h).app M = moduleAffineMap M (h ≫ ιD) :=
  moduleAffineMap_comp_pre M ιD h

example {S N : C} [RingObj S] [ModuleObj S N] (f : R ⟶ S) [IsRingHom f] :
    letI := ModuleObj.scalarRestriction f N
    moduleAffineMap N ιD = moduleAffineMap N (ιD ≫ f) :=
  moduleAffineMap_restrictScalars (N := N) ιD f

example {E : C} [Closed E] (h : E ⟶ D) :
    letI := constantScalarModule D R M
    letI := constantScalarModule E R M
    IsModuleObjHom R ((pre h).app M) :=
  isModuleObjHom_pre_constantScalarModule h

example {N : C} [ModuleObj R N] (g : M ⟶ N) [IsModuleObjHom R g] :
    letI := constantScalarModule D R M
    letI := constantScalarModule D R N
    IsModuleObjHom R ((ihom D).map g) :=
  isModuleObjHom_map_constantScalarModule g

end NoAxiom

section VectorAxiom

variable [VectorKockLawvere R M]

example {T : C} (F : T ⊗ D ⟶ M) :
    ∃! p : (T ⟶ M) × (T ⟶ M), fst T D ≫ p.1 + (snd T D ≫ ιD) • (fst T D ≫ p.2) = F :=
  (vectorKockLawvere_iff R M).mp inferInstance T F

example {E T : C} [Closed E] (h : E ⟶ D) [IsIso (moduleAffineMap M (h ≫ ιD))]
    (f : T ⟶ (ihom D).obj M) :
    f ≫ (pre h).app M ≫ inv (moduleAffineMap M (h ≫ ιD)) ≫ snd M M =
      f ≫ VectorKockLawvere.principalPart R M := by
  rw [moduleAffineMap_inv_natural_pre_assoc]
  rfl

example {T : C} (f : T ⟶ (ihom D).obj M) (d : T ⟶ D) :
    lift d (𝟙 T) ≫ uncurry f = f ≫ VectorKockLawvere.constantPart R M +
      (d ≫ ιD) • (f ≫ VectorKockLawvere.principalPart R M) := by
  rw [VectorKockLawvere.uncurry_eq_constantPart_add_principalPart,
    AddMonObj.comp_add, ModObj.comp_smul, lift_snd_assoc, lift_fst_assoc, lift_snd_assoc]
  simp only [Category.id_comp]

example {T T' : C} (q : T' ⟶ T) (f : T ⟶ (ihom D).obj M) :
    lift ((q ≫ f) ≫ VectorKockLawvere.constantPart R M)
      ((q ≫ f) ≫ VectorKockLawvere.principalPart R M) ≫ moduleAffineMap M ιD = q ≫ f :=
  VectorKockLawvere.lift_comp_constantPart_principalPart_comp_moduleAffineMap (q ≫ f)

example {T : C} (a b : T ⟶ M) :
    (lift a b ≫ moduleAffineMap M ιD) ≫ (VectorKockLawvere.affineIso R M).inv = lift a b := by
  change (lift a b ≫ (VectorKockLawvere.affineIso R M).hom) ≫
    (VectorKockLawvere.affineIso R M).inv = _
  simp

example {T : C} (f : T ⟶ (ihom D).obj M) :
    f ≫ VectorKockLawvere.constantPart R M =
      lift (toUnit T ≫ firstOrderInfinitesimals.zero R) (𝟙 T) ≫ uncurry f := by
  rw [VectorKockLawvere.constantPart_eq_evalAt, comp_evalAt]

example {T : C} (f : T ⟶ (ihom D).obj M) (r : T ⟶ R) :
    letI := constantScalarModule D R M
    (r • f) ≫ VectorKockLawvere.principalPart R M =
      r • (f ≫ VectorKockLawvere.principalPart R M) := by
  let := constantScalarModule D R M
  exact ((VectorKockLawvere.principalPartHom R M).linearMap T).map_smul r f

example {N T T' : C} [ModuleObj R N] [VectorKockLawvere R N]
    (g : M ⟶ N) [IsModuleObjHom R g] (q : T' ⟶ T) (f : T ⟶ (ihom D).obj M) :
    (q ≫ f ≫ (ihom D).map g) ≫ VectorKockLawvere.principalPart R N =
      q ≫ (f ≫ VectorKockLawvere.principalPart R M) ≫ g := by
  simp only [Category.assoc, VectorKockLawvere.principalPart_natural]

end VectorAxiom

example :
    letI := ModuleObj.regular R
    VectorKockLawvere R R ↔ KockLawvere R :=
  vectorKockLawvere_regular_iff R

end VectorKockLawvereTest
