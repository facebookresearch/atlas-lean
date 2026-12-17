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
import MathlibExtTest.CategoryTheory.GlueData.ThreeCharts
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Tactic.FinCases

/-!
Checks on two proper overlapping charts: the common point is glued, the other points stay
distinct, the chart maps are monic, and both quotient-comparison maps have the stated values.
The empty-family gluing and its explicit quotient are empty. A separate three-chart
regression composes two proper-overlap witnesses through an actual nonempty triple
pullback, checks the exact first-to-third witness and excludes a private chart point.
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

section ThreeChartTransitivity

private abbrev T := ThreeCharts.datum
private abbrev chart₀ : T.J := (0 : Fin 3)
private abbrev chart₁ : T.J := (1 : Fin 3)
private abbrev chart₂ : T.J := (2 : Fin 3)

-- Explicit index/carrier expressions retain exactly Mathlib's completed gluing data.
example : T = GlueData.ofGlueData' ThreeCharts.core := rfl

private theorem eqToHom_apply_cast {A B : Type 0} (h : A = B) (a : A) :
    (eqToHom h) a = cast h a := by
  cases h
  rfl

private def overlap (i j : T.J) (hij : i ≠ j) : Fin 2 ≃ T.V (i, j) :=
  Equiv.cast (by simp [hij])

private theorem overlap_f (i j : T.J) (hij : i ≠ j) (a : Fin 2) :
    T.f i j (overlap i j hij a) = ThreeCharts.chartMap i a := by
  dsimp [T, ThreeCharts.datum, GlueData.ofGlueData', ThreeCharts.core] at i j hij ⊢
  simp [overlap, T, ThreeCharts.datum, GlueData.ofGlueData', GlueData'.f',
    ThreeCharts.core, hij, ThreeCharts.chartMap, eqToHom_apply_cast, Equiv.cast_apply]

private theorem overlap_t (i j : T.J) (hij : i ≠ j) (a : Fin 2) :
    T.t i j (overlap i j hij a) = overlap j i hij.symm a := by
  dsimp [T, ThreeCharts.datum, GlueData.ofGlueData', ThreeCharts.core] at i j hij ⊢
  simp [overlap, T, ThreeCharts.datum, GlueData.ofGlueData', ThreeCharts.core, hij, Ne.symm hij,
    eqToHom_apply_cast, Equiv.cast_apply]

private theorem overlap_related (i j : T.J) (hij : i ≠ j) (a : Fin 2) :
    T.typesRelation ⟨i, ThreeCharts.chartMap i a⟩ ⟨j, ThreeCharts.chartMap j a⟩ := by
  refine ⟨overlap i j hij a, overlap_f i j hij a, ?_⟩
  rw [overlap_t, overlap_f]

-- All three indices are distinct, and both common points have different chart-local labels.
example : chart₀ ≠ chart₁ ∧ chart₀ ≠ chart₂ ∧ chart₁ ≠ chart₂ := by decide

example : ThreeCharts.chartMap 0 (0 : Fin 2) = 0 ∧
    ThreeCharts.chartMap 1 (0 : Fin 2) = 1 ∧ ThreeCharts.chartMap 2 (0 : Fin 2) = 2 ∧
    ThreeCharts.chartMap 0 (1 : Fin 2) = 1 ∧ ThreeCharts.chartMap 1 (1 : Fin 2) = 2 ∧
    ThreeCharts.chartMap 2 (1 : Fin 2) = 0 := by decide

-- Every off-diagonal overlap is proper, not merely the first-to-third overlap.
example (i j : T.J) (hij : i ≠ j) :
    ∃ x : T.U i, ∀ z : T.V (i, j), T.f i j z ≠ x := by
  refine ⟨(2 : Fin 3) + i, ?_⟩
  intro z hz
  obtain ⟨a, rfl⟩ := (overlap i j hij).surjective z
  rw [overlap_f] at hz
  have ha : a.castSucc = (2 : Fin 3) := add_right_cancel hz
  fin_cases a <;> simp at ha

-- The actual middle-chart pullback pairs witnesses from overlaps 0--1 and 1--2.
private def middlePair (a : Fin 2) : Types.PullbackObj (T.f chart₁ chart₀) (T.f chart₁ chart₂) :=
  ⟨⟨T.t chart₀ chart₁ (overlap chart₀ chart₁ (by decide) a),
    overlap chart₁ chart₂ (by decide) a⟩, by rw [overlap_t, overlap_f, overlap_f]⟩

private def triplePoint (a : Fin 2) : pullback (T.f chart₁ chart₀) (T.f chart₁ chart₂) :=
  (Types.pullbackIsoPullback (T.f chart₁ chart₀) (T.f chart₁ chart₂)).inv (middlePair a)

private theorem triplePoint_fst (a : Fin 2) :
    pullback.fst (T.f chart₁ chart₀) (T.f chart₁ chart₂) (triplePoint a) =
      T.t chart₀ chart₁ (overlap chart₀ chart₁ (by decide) a) :=
  ConcreteCategory.congr_hom
    (Types.pullbackIsoPullback_inv_fst (T.f chart₁ chart₀) (T.f chart₁ chart₂)) (middlePair a)

private theorem triplePoint_snd (a : Fin 2) :
    pullback.snd (T.f chart₁ chart₀) (T.f chart₁ chart₂) (triplePoint a) =
      overlap chart₁ chart₂ (by decide) a :=
  ConcreteCategory.congr_hom
    (Types.pullbackIsoPullback_inv_snd (T.f chart₁ chart₀) (T.f chart₁ chart₂)) (middlePair a)

example : Nonempty (pullback (T.f chart₁ chart₀) (T.f chart₁ chart₂)) := ⟨triplePoint 0⟩

-- This is the witness formula used by typesRelation_equivalence.trans, at distinct 0,1,2.
private def composedOverlap (a : Fin 2) : T.V (chart₀, chart₂) :=
  pullback.fst (T.f chart₀ chart₂) (T.f chart₀ chart₁) (T.t' chart₁ chart₀ chart₂ (triplePoint a))

private theorem composedOverlap_fst (a : Fin 2) :
    T.f chart₀ chart₂ (composedOverlap a) = ThreeCharts.chartMap chart₀ a := by
  have h := ConcreteCategory.congr_hom
    (T.tripleFirst_image chart₀ chart₁ chart₂) (triplePoint a)
  change T.f chart₀ chart₂ (composedOverlap a) =
    T.f chart₀ chart₁
      (T.t chart₁ chart₀
        (pullback.fst (T.f chart₁ chart₀) (T.f chart₁ chart₂) (triplePoint a))) at h
  rw [triplePoint_fst] at h
  exact (h.trans (congrArg (T.f chart₀ chart₁)
    (T.t_inv_apply chart₀ chart₁ (overlap chart₀ chart₁ (by decide) a)))).trans
      (overlap_f chart₀ chart₁ (by decide) a)

private theorem composedOverlap_snd (a : Fin 2) :
    T.f chart₂ chart₀ (T.t chart₀ chart₂ (composedOverlap a)) = ThreeCharts.chartMap chart₂ a := by
  have h := ConcreteCategory.congr_hom
    (T.tripleSecond_image chart₀ chart₁ chart₂) (triplePoint a)
  change T.f chart₂ chart₀ (T.t chart₀ chart₂ (composedOverlap a)) =
    T.f chart₂ chart₁
      (T.t chart₁ chart₂
        (pullback.snd (T.f chart₁ chart₀) (T.f chart₁ chart₂) (triplePoint a))) at h
  rw [triplePoint_snd, overlap_t, overlap_f] at h
  exact h

private theorem composedOverlap_eq (a : Fin 2) :
    composedOverlap a = overlap chart₀ chart₂ (by decide) a := by
  let : Mono (T.f chart₀ chart₂) := T.f_mono chart₀ chart₂
  exact (injective_of_mono (T.f chart₀ chart₂))
    ((composedOverlap_fst a).trans (overlap_f chart₀ chart₂ (by decide) a).symm)

-- The common points have local label chains 0→1→2 and 1→2→0 across charts 0,1,2.
example : composedOverlap 0 = overlap chart₀ chart₂ (by decide) 0 ∧
    T.f chart₀ chart₂ (composedOverlap 0) = (0 : Fin 3) ∧
      T.f chart₂ chart₀ (T.t chart₀ chart₂ (composedOverlap 0)) = (2 : Fin 3) :=
  ⟨composedOverlap_eq 0, composedOverlap_fst 0, composedOverlap_snd 0⟩

example : composedOverlap 1 = overlap chart₀ chart₂ (by decide) 1 ∧
    T.f chart₀ chart₂ (composedOverlap 1) = (1 : Fin 3) ∧
      T.f chart₂ chart₀ (T.t chart₀ chart₂ (composedOverlap 1)) = (0 : Fin 3) :=
  ⟨composedOverlap_eq 1, composedOverlap_fst 1, composedOverlap_snd 1⟩

-- Apply the production transitivity theorem itself, then its colimit identification criterion.
private theorem three_transitive (a : Fin 2) :
    T.typesRelation ⟨chart₀, ThreeCharts.chartMap chart₀ a⟩
      ⟨chart₂, ThreeCharts.chartMap chart₂ a⟩ :=
  T.typesRelation_equivalence.trans
    (overlap_related chart₀ chart₁ (by decide) a) (overlap_related chart₁ chart₂ (by decide) a)

example (a : Fin 2) :
    T.ι chart₀ (ThreeCharts.chartMap chart₀ a) = T.ι chart₂ (ThreeCharts.chartMap chart₂ a) :=
  (T.types_ι_eq_iff_relation chart₀ chart₂ _ _).2 (three_transitive a)

-- The private point of chart 0 is not identified with any point of chart 2.
private theorem outside_not_related (y : Fin 3) :
    ¬ T.typesRelation ⟨chart₀, (2 : Fin 3)⟩ ⟨chart₂, y⟩ := by
  rintro ⟨z, hz, _⟩
  obtain ⟨a, rfl⟩ := (overlap chart₀ chart₂ (by decide)).surjective z
  rw [overlap_f] at hz
  fin_cases a
  · change (0 : Fin 3) = 2 at hz
    exact (by decide : (0 : Fin 3) ≠ 2) hz
  · change (1 : Fin 3) = 2 at hz
    exact (by decide : (1 : Fin 3) ≠ 2) hz

example (y : Fin 3) : T.ι chart₀ (2 : Fin 3) ≠ T.ι chart₂ y := by
  intro h
  exact outside_not_related y ((T.types_ι_eq_iff_relation chart₀ chart₂ _ _).1 h)

end ThreeChartTransitivity

end MathlibExtTest.CategoryTheory.GlueData.TypesTests
