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

/-!
# Zero-extension comparison across independent index and category worlds

Integer modules with small carriers form the fixed target category. The degree
index is lifted to universe three, independently of that category. Extension
along `n ↦ n+1` keeps a nonzero degree-zero integer term at the lifted degree one.
Its native degree chart defines the input before the functor comparison is used.
The comparison preserves this coordinate, and the extended multiplication-by-three
map sends the same input to three. The complete naturality square retains this map.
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

/-- The large-index comparison preserves the independently charted nonzero input,
and its full naturality square preserves the actual multiplication-by-three map. -/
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
  have htriple : coordinateTriple = triple := by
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
  refine ⟨?_, ?_, comparison.hom.naturality φ⟩
  · rw [hcoordinate]
    rfl
  · rw [htriple]
    rfl

end MathlibExtTest.MapExtendIndependentWorlds
