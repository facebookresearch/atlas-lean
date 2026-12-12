/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.Embedding.MapExtend
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Single
import Mathlib.Data.ULift
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Zero-extension comparison for small and lifted integer modules

The in-image clauses instantiate `mapHomologicalComplexExtendIso_hom_app_f`
for the identity functor on `ModuleCat.{0} ℤ` and for the nonidentity functor
`doubleFunctor ⋙ ModuleCat.uliftFunctor.{1, 0} ℤ` from small integer modules
to `ModuleCat.{1} ℤ`. The degree index is independently lifted to universe
three. Native extension charts choose the integer input and the nonzero
two-coordinate input before either comparison is used.

The multiplication-by-three and generic naturality clauses record fixture
behavior and standard naturality. At degree `-1`, outside the natural-to-integer
embedding, native extension and zero preservation give zero source and target
objects. The charted morphism equality there follows from uniqueness out of a
zero object.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace MathlibExtTest.MapExtendIndependentWorlds

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev F : C ⥤ C := 𝟭 C

private def liftedShape : ComplexShape (ULift.{3} ℕ) where
  Rel a b := b.down + 1 = a.down
  next_eq h h' := by
    apply ULift.ext
    exact Nat.add_right_cancel (h.trans h'.symm)
  prev_eq h h' := by
    apply ULift.ext
    exact h.symm.trans h'

private def embedding : (ComplexShape.down ℕ).Embedding liftedShape where
  f n := ULift.up (n + 1)
  injective_f := by
    intro a b h
    exact Nat.add_right_cancel (congrArg ULift.down h)
  rel h := by
    change (_ + 1) + 1 = _ + 1
    exact congrArg (fun n : ℕ => n + 1) h

private abbrev K : ChainComplex C ℕ := (ChainComplex.single₀ C).obj Z
private abbrev triple : Z ⟶ Z := ModuleCat.ofHom ((3 : ℤ) • LinearMap.id)
private abbrev φ : K ⟶ K := (ChainComplex.single₀ C).map triple
private abbrev degree : ULift.{3} ℕ := ULift.up 1

private abbrev mappedK : ChainComplex C ℕ :=
  (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K

private abbrev mappedChart : (mappedK.extend embedding).X degree ≅ Z :=
  mappedK.extendXIso embedding (i := 0) (i' := degree) rfl

private abbrev chart : (K.extend embedding).X degree ≅ Z :=
  K.extendXIso embedding (i := 0) (i' := degree) rfl

private abbrev comparison :
    F.mapHomologicalComplex (ComplexShape.down ℕ) ⋙ embedding.extendFunctor C ≅
      embedding.extendFunctor C ⋙ F.mapHomologicalComplex liftedShape :=
  F.mapHomologicalComplexExtendIso embedding

private abbrev coordinateComparison : Z ⟶ Z :=
  mappedChart.inv ≫ (comparison.hom.app K).f degree ≫ chart.hom

private abbrev extendedTriple : K.extend embedding ⟶ K.extend embedding :=
  HomologicalComplex.extendMap φ embedding

private abbrev coordinateTriple : Z ⟶ Z :=
  chart.inv ≫ extendedTriple.f degree ≫ chart.hom

private theorem coordinateTriple_eq_triple : coordinateTriple = triple := by
  have hf : extendedTriple.f degree = chart.hom ≫ φ.f 0 ≫ chart.inv :=
    HomologicalComplex.extendMap_f φ embedding (i := 0) (i' := degree) rfl
  have hterm : chart.inv ≫ extendedTriple.f degree ≫ chart.hom = φ.f 0 := by
    let c := K.extendXIso embedding (i := 0) (i' := degree) rfl
    let m := φ.f 0
    have hc : c.inv ≫ c.hom = (𝟙 (K.X 0) : K.X 0 ⟶ K.X 0) := c.inv_hom_id
    have hleft : c.inv ≫ (c.hom ≫ (m ≫ c.inv)) = m ≫ c.inv :=
      (Category.assoc c.inv c.hom (m ≫ c.inv)).symm.trans
        ((congrArg (fun a : K.X 0 ⟶ K.X 0 => a ≫ (m ≫ c.inv)) hc).trans
          (Category.id_comp (m ≫ c.inv)))
    have hright : (m ≫ c.inv) ≫ c.hom = m :=
      (Category.assoc m c.inv c.hom).trans
        ((congrArg (fun a : K.X 0 ⟶ K.X 0 => m ≫ a) hc).trans
          (Category.comp_id m))
    have hf' : extendedTriple.f degree = c.hom ≫ m ≫ c.inv := hf
    exact (congrArg
        (fun a : (K.extend embedding).X degree ⟶ (K.extend embedding).X degree =>
          c.inv ≫ a ≫ c.hom) hf').trans
      ((congrArg (fun a : K.X 0 ⟶ (K.extend embedding).X degree => a ≫ c.hom)
        hleft).trans hright)
  exact hterm.trans (ChainComplex.single₀_map_f_zero triple)

/-- The first clause uses the public comparison on a charted integer input.
The other clauses record the multiplication-by-three fixture and the standard
naturality equation of the comparison as a natural isomorphism. -/
example :
    coordinateComparison.hom (1 : ℤ) = (1 : ℤ) ∧
      coordinateTriple.hom (1 : ℤ) = (3 : ℤ) ∧
      (F.mapHomologicalComplex (ComplexShape.down ℕ) ⋙ embedding.extendFunctor C).map φ ≫
          comparison.hom.app K =
        comparison.hom.app K ≫
          (embedding.extendFunctor C ⋙ F.mapHomologicalComplex liftedShape).map φ := by
  have hc : (comparison.hom.app K).f degree ≫ chart.hom = mappedChart.hom := by
    exact F.mapHomologicalComplexExtendIso_hom_app_f embedding K 0 degree rfl
  have hcoordinate : coordinateComparison = 𝟙 Z := by
    dsimp only [coordinateComparison]
    exact
      (congrArg
        (fun z : (mappedK.extend embedding).X degree ⟶ Z => mappedChart.inv ≫ z) hc).trans
        mappedChart.inv_hom_id
  have htriple : coordinateTriple = triple := coordinateTriple_eq_triple
  refine ⟨?_, ?_, comparison.hom.naturality φ⟩
  · rw [hcoordinate]
    rfl
  · rw [htriple]
    rfl

namespace DistinctCategoryWorlds

private abbrev C := ModuleCat.{0} ℤ
private abbrev D := ModuleCat.{1} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ

/-- The private test functor doubles the module, so it is a genuinely
nonidentity construction before the independent universe lift. -/
private def doubleFunctor : C ⥤ C where
  obj M := ModuleCat.of ℤ (M × M)
  map {M N} f := ModuleCat.ofHom (R := ℤ) (X := M × M) (Y := N × N)
    (f.hom.prodMap f.hom)
  map_id M := by
    apply ModuleCat.hom_injective
    exact LinearMap.ext (fun x => rfl)
  map_comp f g := by
    apply ModuleCat.hom_injective
    exact LinearMap.ext (fun x => rfl)

private instance instDoubleFunctorPreservesZero : doubleFunctor.PreservesZeroMorphisms where
  map_zero M N := by
    apply ModuleCat.hom_injective
    exact LinearMap.ext (fun x => rfl)

private abbrev F : C ⥤ D := doubleFunctor ⋙ ModuleCat.uliftFunctor.{1, 0} ℤ
private abbrev V : D := F.obj Z
private abbrev K : ChainComplex C ℕ := (ChainComplex.single₀ C).obj Z
private abbrev triple : Z ⟶ Z := ModuleCat.ofHom ((3 : ℤ) • LinearMap.id)
private abbrev φ : K ⟶ K := (ChainComplex.single₀ C).map triple
private abbrev mappedK := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K
private abbrev rawChart : (K.extend embedding).X degree ≅ Z :=
  K.extendXIso embedding (i := 0) (i' := degree) rfl
private abbrev mappedChart : (mappedK.extend embedding).X degree ≅ V :=
  mappedK.extendXIso embedding (i := 0) (i' := degree) rfl
private abbrev comparison := F.mapHomologicalComplexExtendIso embedding
private abbrev coordinateComparison : V ⟶ V :=
  mappedChart.inv ≫ (comparison.hom.app K).f degree ≫ F.map rawChart.hom
private abbrev extendedTriple := HomologicalComplex.extendMap φ embedding
private abbrev coordinateTriple : Z ⟶ Z :=
  rawChart.inv ≫ extendedTriple.f degree ≫ rawChart.hom
private abbrev unitPair : V := ULift.up ((1 : ℤ), (2 : ℤ))

/-- A nonzero two-coordinate input is independently chosen before the extension
comparison; the doubled map is computed coordinatewise. -/
example : (F.map triple).hom unitPair = ULift.up ((3 : ℤ), (6 : ℤ)) ∧
    unitPair ≠ 0 ∧ (F.map triple).hom unitPair ≠ unitPair := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    have hfirst := congrArg (fun x : V => x.down.1) h
    have hzero : ((0 : V).down).1 = (0 : ℤ) := rfl
    have hone : (1 : ℤ) = 0 := hfirst.trans hzero
    norm_num at hone
  · intro h
    have hvalue : (F.map triple).hom unitPair = ULift.up ((3 : ℤ), (6 : ℤ)) := rfl
    have hfirst := congrArg (fun x : V => x.down.1) (hvalue.symm.trans h)
    norm_num [unitPair] at hfirst

/-- The first clause uses the public comparison for the nonidentity functor
between the two module-category universes. The remaining clauses record the
multiplication-by-three fixture and standard naturality. -/
example : coordinateComparison.hom unitPair = unitPair ∧
    (F.map coordinateTriple).hom unitPair = ULift.up ((3 : ℤ), (6 : ℤ)) ∧
    (F.mapHomologicalComplex (ComplexShape.down ℕ) ⋙ embedding.extendFunctor D).map φ ≫
        comparison.hom.app K =
      comparison.hom.app K ≫
        (embedding.extendFunctor C ⋙ F.mapHomologicalComplex _).map φ := by
  have hc : (comparison.hom.app K).f degree ≫ F.map rawChart.hom = mappedChart.hom :=
    F.mapHomologicalComplexExtendIso_hom_app_f embedding K 0 degree rfl
  have hcoordinate : coordinateComparison = 𝟙 V := by
    exact (congrArg
      (fun z : (mappedK.extend embedding).X degree ⟶ V => mappedChart.inv ≫ z) hc).trans
      mappedChart.inv_hom_id
  have htriple : coordinateTriple = triple :=
    MathlibExtTest.MapExtendIndependentWorlds.coordinateTriple_eq_triple
  refine ⟨?_, ?_, comparison.hom.naturality φ⟩
  · rw [hcoordinate]
    rfl
  · rw [htriple]
    rfl


private abbrev outsideK := (CochainComplex.single₀ C).obj Z
private abbrev outsideMappedK := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj outsideK
private abbrev outsideSource : D :=
  (outsideMappedK.extend ComplexShape.embeddingUpNat).X (-1)
private abbrev outsideTarget : D :=
  F.obj ((outsideK.extend ComplexShape.embeddingUpNat).X (-1))

private theorem outside_not_in_image (n : ℕ) :
    ComplexShape.embeddingUpNat.f n ≠ (-1 : ℤ) := by
  intro h
  change (n : ℤ) = -1 at h
  omega

private theorem outside_source_isZero : IsZero outsideSource :=
  outsideMappedK.isZero_extend_X ComplexShape.embeddingUpNat (-1) outside_not_in_image

private theorem outside_target_isZero : IsZero outsideTarget :=
  F.map_isZero (outsideK.isZero_extend_X ComplexShape.embeddingUpNat (-1)
    outside_not_in_image)

private abbrev outsideSourceChart : outsideSource ≅ (0 : D) :=
  outside_source_isZero.iso (Limits.isZero_zero D)
private abbrev outsideTargetChart : outsideTarget ≅ (0 : D) :=
  outside_target_isZero.iso (Limits.isZero_zero D)
private abbrev outsideComparison : (0 : D) ⟶ (0 : D) :=
  outsideSourceChart.inv ≫
    ((F.mapHomologicalComplexExtendIso ComplexShape.embeddingUpNat).hom.app outsideK).f (-1) ≫
      outsideTargetChart.hom

/-- Native zero extension vanishes at the negative degree outside the embedding.
The charted morphism equality follows from uniqueness out of a zero object. -/
example : (∀ n : ℕ, ComplexShape.embeddingUpNat.f n ≠ (-1 : ℤ)) ∧
    outsideComparison = (𝟙 (0 : D) : (0 : D) ⟶ (0 : D)) := by
  exact ⟨outside_not_in_image, (Limits.isZero_zero D).eq_of_src _ _⟩

end DistinctCategoryWorlds

end MathlibExtTest.MapExtendIndependentWorlds
