/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.CartanEilenberg.IntHorseshoeComparison
import MathlibExt.Algebra.Homology.CartanEilenberg.IntComparison
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.EnoughInjectives
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# A torsion client of the standalone ordinary-enough-injectives CE constructor

The genuine CE model of Z/6 supplies an actual stored injective homology
resolution. Its native augmentation embeds the original nonzero generator
into the actual injective degree-zero term. The nonidentity, nonmono map ×2
acts on that element by ×2; its image is nonzero and killed by 3.
The client uses the constructor and actual augmentation/map APIs, with no
chosen total, unpublished edge/model interface, or expected-map certificate.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace MathlibExtTest.StandaloneInjectiveCEZSix

abbrev G : AddCommGrpCat := AddCommGrpCat.of (ZMod 6)
def A : CochainComplex AddCommGrpCat ℤ := (HomologicalComplex.single AddCommGrpCat (.up ℤ) 0).obj G
abbrev P := CartanEilenbergHorseshoesInt.ofEnoughInjectives A
abbrev Q := CartanEilenbergResolutionInt.ofEnoughInjectives A
abbrev I := Q.homologyInjectiveResolution 0

def twice : G ⟶ G := AddCommGrpCat.ofHom (2 • AddMonoidHom.id (ZMod 6))
@[simp] theorem twice_apply (x : G) : twice x = 2 • x := rfl
def twiceComplex : A ⟶ A := (HomologicalComplex.single AddCommGrpCat (.up ℤ) 0).map twice
def twiceOp : A.op ⟶ A.op := (HomologicalComplex.opFunctor AddCommGrpCat (.up ℤ)).map twiceComplex.op
def comparison := CartanEilenbergHorseshoesInt.comparisonOfMap P P twiceOp
def bicomplexMap : Q.bicomplex ⟶ Q.bicomplex := comparison.integerBicomplexMap

theorem bicomplexMap_augmentation : colZeroMap bicomplexMap ≫ Q.aug = Q.aug ≫ twiceOp :=
  comparison.integerRowZeroMap_augmentation

def resolutionMap : InjectiveResolution.Hom I I (homologyMap twiceOp 0).unop :=
  Q.homologyInjectiveResolutionHom Q twiceOp bicomplexMap bicomplexMap_augmentation 0

def originalObjectIso : G ≅ (A.op.homology 0).unop :=
  (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 G).symm ≪≫ A.op.homologyUnop 0

def originalUnit : G ⟶ I.cocomplex.X 0 := originalObjectIso.hom ≫ I.ι.f 0

instance originalUnit_mono : Mono originalUnit := by dsimp [originalUnit]; infer_instance

example : Injective (I.cocomplex.X 0) := inferInstance

theorem twice_not_identity : twice ≠ 𝟙 G := by
  intro h
  have h1 := congrArg (fun f : G ⟶ G => f (1 : ZMod 6)) h
  norm_num [twice] at h1

theorem twice_not_mono : ¬ Mono twice := by
  intro h
  have hi := (AddCommGrpCat.mono_iff_injective twice).mp h
  have h3 : (3 : ZMod 6) = 0 := hi (by norm_num [twice])
  norm_num at h3

theorem originalObjectIso_twice :
    originalObjectIso.hom ≫ (homologyMap twiceOp 0).unop = twice ≫ originalObjectIso.hom := by
  have h := HomologicalComplex.homologyOp_hom_naturality twiceComplex 0
  have hu := congrArg (fun f : A.op.homology 0 ⟶ Opposite.op (A.homology 0) => f.unop) h
  have hu' : (A.op.homologyUnop 0).hom ≫ (homologyMap twiceOp 0).unop =
      homologyMap twiceComplex 0 ≫ (A.op.homologyUnop 0).hom := by
    simpa only [unop_comp, Quiver.Hom.unop_op] using hu
  change ((HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 G).inv ≫
      (A.op.homologyUnop 0).hom) ≫ (homologyMap twiceOp 0).unop =
    twice ≫ ((HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 G).inv ≫
      (A.op.homologyUnop 0).hom)
  rw [Category.assoc, hu', ← Category.assoc,
    HomologicalComplex.singleObjHomologySelfIso_inv_naturality, Category.assoc]

theorem originalUnit_resolutionMap : originalUnit ≫ resolutionMap.hom.f 0 = twice ≫ originalUnit := by
  have h := resolutionMap.ι_f_zero_comp_hom_f_zero
  rw [CochainComplex.single₀_map_f_zero] at h
  change (originalObjectIso.hom ≫ I.ι.f 0) ≫ resolutionMap.hom.f 0 =
    twice ≫ (originalObjectIso.hom ≫ I.ι.f 0)
  rw [Category.assoc, h, ← Category.assoc, originalObjectIso_twice, Category.assoc]

def generator : I.cocomplex.X 0 := originalUnit (1 : ZMod 6)

theorem generator_ne_zero : generator ≠ 0 := by
  intro h
  have hi := (AddCommGrpCat.mono_iff_injective originalUnit).mp inferInstance
  have h1 : (1 : ZMod 6) = 0 := hi (by simpa only [generator, map_zero] using h)
  norm_num at h1

theorem resolutionMap_generator : resolutionMap.hom.f 0 generator = 2 • generator := by
  have h := congrArg (fun f : G ⟶ I.cocomplex.X 0 => f (1 : ZMod 6)) originalUnit_resolutionMap
  simpa only [AddCommGrpCat.comp_apply, generator, twice_apply, map_nsmul] using h

theorem twice_generator_ne_zero : 2 • generator ≠ 0 := by
  intro h
  have hi := (AddCommGrpCat.mono_iff_injective originalUnit).mp inferInstance
  have hu : originalUnit (2 • (1 : ZMod 6)) = originalUnit 0 := by
    simpa only [map_nsmul, map_zero, generator] using h
  have h2 : 2 • (1 : ZMod 6) = 0 := hi hu
  norm_num at h2

theorem three_times_twice_generator : 3 • (2 • generator) = 0 := by
  have h : (3 : ℕ) • (2 • (1 : ZMod 6)) = 0 := by norm_num
  have hu := congrArg originalUnit h
  simpa only [map_nsmul, map_zero, generator] using hu

end MathlibExtTest.StandaloneInjectiveCEZSix
