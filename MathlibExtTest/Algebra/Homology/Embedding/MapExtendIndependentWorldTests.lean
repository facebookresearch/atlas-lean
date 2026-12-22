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

/-!
# Zero-extension comparison across two module categories

The zero-extension comparison is evaluated at an in-image degree for the identity functor on
small integer modules and for the functor that doubles an integer module and lifts its
carrier to the next universe. The latter maps `ModuleCat.{0} ℤ` to `ModuleCat.{1} ℤ`.

The embedding sends n to `ULift.up (n + 1)` in an index type in universe three. The complex is
concentrated in degree zero. Extension charts choose the integer 1 and the pair (1, 2) before
applying `mapHomologicalComplexExtendIso_hom_app_f`; its charted component fixes these inputs.
The separate doubled-functor fixture maps (1, 2) to (3, 6) under multiplication by three and
shows that the input is nonzero and changed by that map.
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

/-- The identity-functor comparison fixes the charted integer 1 in the in-image degree. -/
example : coordinateComparison.hom (1 : ℤ) = (1 : ℤ) := by
  have hc : (comparison.hom.app K).f degree ≫ chart.hom = mappedChart.hom := by
    exact F.mapHomologicalComplexExtendIso_hom_app_f embedding K 0 degree rfl
  have hcoordinate : coordinateComparison = 𝟙 Z := by
    dsimp only [coordinateComparison]
    exact
      (congrArg
        (fun z : (mappedK.extend embedding).X degree ⟶ Z => mappedChart.inv ≫ z) hc).trans
        mappedChart.inv_hom_id
  exact congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) hcoordinate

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
private abbrev mappedK := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K
private abbrev rawChart : (K.extend embedding).X degree ≅ Z :=
  K.extendXIso embedding (i := 0) (i' := degree) rfl
private abbrev mappedChart : (mappedK.extend embedding).X degree ≅ V :=
  mappedK.extendXIso embedding (i := 0) (i' := degree) rfl
private abbrev comparison := F.mapHomologicalComplexExtendIso embedding
private abbrev coordinateComparison : V ⟶ V :=
  mappedChart.inv ≫ (comparison.hom.app K).f degree ≫ F.map rawChart.hom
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

/-- The comparison for the doubled, universe-lifted functor fixes the chosen nonzero pair. -/
example : coordinateComparison.hom unitPair = unitPair := by
  have hc : (comparison.hom.app K).f degree ≫ F.map rawChart.hom = mappedChart.hom :=
    F.mapHomologicalComplexExtendIso_hom_app_f embedding K 0 degree rfl
  have hcoordinate : coordinateComparison = 𝟙 V := by
    exact (congrArg
      (fun z : (mappedK.extend embedding).X degree ⟶ V => mappedChart.inv ≫ z) hc).trans
      mappedChart.inv_hom_id
  exact congrArg (fun f : V ⟶ V => f.hom unitPair) hcoordinate

end DistinctCategoryWorlds

end MathlibExtTest.MapExtendIndependentWorlds
