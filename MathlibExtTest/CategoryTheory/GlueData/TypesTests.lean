/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.GlueData.Basic
import MathlibExt.CategoryTheory.GlueData.Types
import MathlibExtTest.CategoryTheory.GlueData.Examples

/-!
Checks on two proper overlapping charts: the common point is glued, the other points stay
distinct, the chart maps are monic, and both quotient-comparison maps have the stated values.
The empty-family gluing and its explicit quotient are empty.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MathlibExtTest.CategoryTheory.GlueData.Examples

namespace MathlibExtTest.CategoryTheory.GlueData.TypesTests

-- A general category with only the indicated colimits suffices for chart epimorphy.
section OnlySelectedColimits

universe u v

variable {C : Type u} [Category.{v} C] (D : GlueData C)
  [HasMulticoequalizer D.diagram] [HasCoproduct D.U]

example : Epi (Sigma.desc D.ι) := GlueData.epi_sigmaDesc_ι D

end OnlySelectedColimits

private abbrev D := twoCharts.{0}

private theorem common_point : D.ι left (ULift.up (1 : Fin 2)) =
    D.ι right (ULift.up (0 : Fin 2)) := by
  classical
  apply (D.types_ι_eq_iff_relation left right _ _).2
  have hLR : (ULift.up false : ULift.{0} Bool) ≠ ULift.up true := by decide
  simp [GlueData.typesRelation, D, twoCharts, twoChartsCore, left, right,
    GlueData.ofGlueData', GlueData'.f', hLR]
  refine ⟨?_, rfl, rfl⟩
  refine cast ?_ (ULift.up PUnit.unit : ULift.{0} PUnit)
  exact (ite_eq_right hLR).symm

example : D.ι left (ULift.up (1 : Fin 2)) = D.ι right (ULift.up (0 : Fin 2)) :=
  common_point

private theorem endpoints_distinct :
    D.ι left (ULift.up (0 : Fin 2)) ≠ D.ι right (ULift.up (1 : Fin 2)) := by
  classical
  intro h
  have hrel := (D.types_ι_eq_iff_relation left right _ _).1 h
  have hLR : (ULift.up false : ULift.{0} Bool) ≠ ULift.up true := by decide
  simp [GlueData.typesRelation, D, twoCharts, twoChartsCore, left, right,
    GlueData.ofGlueData', GlueData'.f', hLR] at hrel
  obtain ⟨x, hx, hy⟩ := hrel
  change (ULift.up (1 : Fin 2) : ULift (Fin 2)) = ULift.up (0 : Fin 2) at hx
  exact (by decide : (1 : Fin 2) ≠ 0) (congrArg ULift.down hx)

example : D.ι left (ULift.up (0 : Fin 2)) ≠ D.ι right (ULift.up (1 : Fin 2)) :=
  endpoints_distinct

example : D.ι left (ULift.up (0 : Fin 2)) ≠ D.ι left (ULift.up (1 : Fin 2)) := by
  intro h
  have he := (injective_of_mono (D.ι left)) h
  have hfin : (0 : Fin 2) = 1 := congrArg ULift.down he
  exact (by decide : (0 : Fin 2) ≠ 1) hfin

example : Mono (D.ι right) := inferInstance

example (i : D.J) : Mono (D.ι i) := GlueData.types_ι_mono D i

example : IsPullback (D.f left right) (D.t left right ≫ D.f right left)
    (D.ι left) (D.ι right) :=
  D.types_overlap_isPullback left right

example : D.typesGluedQuotientIso.hom (D.ι left (ULift.up (0 : Fin 2))) =
    Quotient.mk D.typesSetoid ⟨left, ULift.up (0 : Fin 2)⟩ := by
  exact congrArg (fun f : D.U left ⟶ D.typesQuotient ↦ f (ULift.up (0 : Fin 2)))
    (D.ι_typesGluedQuotientIso_hom left)

example : D.typesGluedQuotientIso.inv
    (Quotient.mk D.typesSetoid ⟨right, ULift.up (1 : Fin 2)⟩) =
      D.ι right (ULift.up (1 : Fin 2)) := by
  exact congrArg (fun f : D.U right ⟶ D.glued ↦ f (ULift.up (1 : Fin 2)))
    (D.typesQuotientChart_typesGluedQuotientIso_inv right)

example (x : D.glued) :
    D.typesGluedQuotientIso.inv (D.typesGluedQuotientIso.hom x) = x :=
  ConcreteCategory.congr_hom D.typesGluedQuotientIso.hom_inv_id x

example (x : D.typesQuotient) :
    D.typesGluedQuotientIso.hom (D.typesGluedQuotientIso.inv x) = x :=
  ConcreteCategory.congr_hom D.typesGluedQuotientIso.inv_hom_id x

example (i j : D.J) (x : D.U i) (y : D.U j) :
    D.typesRelation ⟨i, x⟩ ⟨j, y⟩ ↔
      ∃ z : D.V (i, j), D.f i j z = x ∧ D.f j i (D.t i j z) = y := Iff.rfl

example : _root_.Equivalence D.typesRelation := D.typesRelation_equivalence

example (i : D.J) (x : D.U i) : D.typesSetoid.r ⟨i, x⟩ ⟨i, x⟩ :=
  D.typesSetoid.refl _

-- Both universal-property objects are used, including their actual quotient-lift map.
example (E : Multicofork D.diagram) (i : D.J) (x : D.U i) :
    D.typesQuotientDesc E (Quotient.mk D.typesSetoid ⟨i, x⟩) = E.π i x := rfl

example (E : Multicofork D.diagram) (i : D.J) :
    D.typesQuotientChart i ≫ D.typesQuotientCoconeIsColimit.desc E = E.π i :=
  D.typesQuotientCoconeIsColimit.fac E (.right i)

example (E : Multicofork D.diagram) (m : D.typesQuotient ⟶ E.pt)
    (hm : ∀ i, D.typesQuotientChart i ≫ m = E.π i) :
    m = D.typesQuotientDesc E := by
  apply ConcreteCategory.hom_ext
  intro q
  refine Quotient.inductionOn q ?_
  rintro ⟨i, x⟩
  exact ConcreteCategory.congr_hom (hm i) x

example (i j : D.J) :
    D.f i j ≫ D.typesQuotientCocone.π i =
      D.t i j ≫ D.f j i ≫ D.typesQuotientCocone.π j :=
  D.typesQuotientCocone.condition ⟨i, j⟩

-- The quotient-lift into the selected gluing separates the two endpoints and
-- identifies the two overlap points.
example : D.typesQuotientDesc (Multicoequalizer.multicofork D.diagram)
      (D.typesQuotientChart left (ULift.up (0 : Fin 2))) ≠
    D.typesQuotientDesc (Multicoequalizer.multicofork D.diagram)
      (D.typesQuotientChart right (ULift.up (1 : Fin 2))) :=
  endpoints_distinct

example : D.typesQuotientDesc (Multicoequalizer.multicofork D.diagram)
      (D.typesQuotientChart left (ULift.up (1 : Fin 2))) =
    D.typesQuotientDesc (Multicoequalizer.multicofork D.diagram)
      (D.typesQuotientChart right (ULift.up (0 : Fin 2))) :=
  common_point

-- The two transition image equations are consumed at all chart-index triples.
example (i j k : D.J) :
    D.t' j i k ≫ pullback.fst (D.f i k) (D.f i j) ≫ D.f i k =
      pullback.fst (D.f j i) (D.f j k) ≫ D.t j i ≫ D.f i j :=
  D.tripleFirst_image i j k

example (i j k : D.J) :
    D.t' j i k ≫ pullback.fst (D.f i k) (D.f i j) ≫ D.t i k ≫ D.f k i =
      pullback.snd (D.f j i) (D.f j k) ≫ D.t j k ≫ D.f k j :=
  D.tripleSecond_image i j k

example : Epi (Sigma.desc D.ι) := D.epi_sigmaDesc_ι

example (x : emptyCharts.{0}.glued) : False := by
  obtain ⟨i, y, h⟩ := emptyCharts.types_ι_jointly_surjective x
  exact i.elim

example (x : emptyCharts.{0}.typesQuotient) : False := by
  refine Quotient.inductionOn x ?_
  intro a
  exact a.1.elim

end MathlibExtTest.CategoryTheory.GlueData.TypesTests
