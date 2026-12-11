/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Abelian.Ext.DiagramSectionRetraction
import MathlibExtTest.CategoryTheory.Abelian.Ext.ArrowIntegerYonedaTests

meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-!
# Different sections of a nonsplit extension diagram

The middle arrow is multiplication by `3` on `ℤ/4`; the two endpoints are
the identity on `ℤ/2`. Both sections of the index recover the native nonsplit
`ℤ/2 → ℤ/4 → ℤ/2` extension class. The middle map remains nonidentity, and
the equality of the readers follows from the actual morphism of sections.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian ComposableArrows

namespace DiagramSectionChoiceTests

abbrev Base := ArrowIntegerYonedaTests.Base
abbrev Two := ArrowIntegerYonedaTests.Two
abbrev Four := ArrowIntegerYonedaTests.Four
abbrev I := Fin 2
abbrev J := Fin 1
abbrev IndexDiagrams := I ⥤ Base
abbrev PointDiagrams := J ⥤ Base
abbrev projection : I ⥤ J := (Functor.const I).obj (0 : J)
abbrev pick (i : I) : J ⥤ I := (Functor.const J).obj i
abbrev X : PointDiagrams := (Functor.const J).obj Two
abbrev inflation : PointDiagrams ⥤ IndexDiagrams :=
  (Functor.whiskeringLeft I J Base).obj projection
abbrev A : IndexDiagrams := inflation.obj X
abbrev pointEvaluation : PointDiagrams ⥤ Base := (evaluation J Base).obj 0

private instance : HasExt.{1} IndexDiagrams := HasExt.standard _
private instance : HasExt.{1} PointDiagrams := HasExt.standard _

def sectionIso (i : I) : pick i ⋙ projection ≅ 𝟭 J :=
  NatIso.ofComponents (fun j => eqToIso (Subsingleton.elim _ _))
    (by intros; exact Subsingleton.elim _ _)

def sectionMap : pick 0 ⟶ pick 1 where
  app _ := homOfLE (show (0 : I) ≤ 1 by decide)
  naturality _ := Subsingleton.elim _ _

theorem sectionMap_over_projection :
    Functor.whiskerRight sectionMap projection ≫ (sectionIso 1).hom = (sectionIso 0).hom := by
  ext j
  exact Subsingleton.elim _ _

def tripleFour : Four ⟶ Four := (3 : ℕ) • 𝟙 Four

theorem tripleFour_one : tripleFour.hom (1 : ZMod 4) = 3 := by
  change (3 : ℕ) • (1 : ZMod 4) = 3
  norm_num [nsmul_eq_mul]

theorem tripleFour_ne_id : tripleFour ≠ 𝟙 Four := by
  intro h
  have he := congrArg (fun f : Four ⟶ Four => f.hom (1 : ZMod 4)) h
  rw [tripleFour_one] at he
  exact (by decide : (3 : ZMod 4) ≠ 1) he

private theorem inclusion_triple :
    ArrowIntegerYonedaTests.inclusion ≫ tripleFour = ArrowIntegerYonedaTests.inclusion := by
  apply ModuleCat.hom_ext
  ext x
  change (3 : ℕ) • ArrowIntegerYonedaTests.inclusion.hom x =
    ArrowIntegerYonedaTests.inclusion.hom x
  rw [← map_nsmul, nsmul_eq_mul, show (3 : ZMod 2) = 1 by decide, one_mul]

private theorem triple_quotient :
    tripleFour ≫ ArrowIntegerYonedaTests.quotient = ArrowIntegerYonedaTests.quotient := by
  apply ModuleCat.hom_ext
  ext x
  change ArrowIntegerYonedaTests.quotient.hom ((3 : ℕ) • x) =
    ArrowIntegerYonedaTests.quotient.hom x
  rw [map_nsmul, nsmul_eq_mul, show (3 : ZMod 2) = 1 by decide, one_mul]

def middle : IndexDiagrams := ComposableArrows.mk₁ tripleFour

def inclusion : A ⟶ middle :=
  ComposableArrows.homMk₁ ArrowIntegerYonedaTests.inclusion ArrowIntegerYonedaTests.inclusion
    (by simpa only [Category.id_comp] using inclusion_triple.symm)

def quotient : middle ⟶ A :=
  ComposableArrows.homMk₁ ArrowIntegerYonedaTests.quotient ArrowIntegerYonedaTests.quotient
    (by simpa only [Category.comp_id] using triple_quotient)

def row : ShortComplex IndexDiagrams := ShortComplex.mk inclusion quotient (by
  apply ComposableArrows.hom_ext₁
  · exact ArrowIntegerYonedaTests.nonsplitRow.zero
  · exact ArrowIntegerYonedaTests.nonsplitRow.zero)

theorem row_shortExact : row.ShortExact := by
  haveI : Mono ArrowIntegerYonedaTests.inclusion :=
    ArrowIntegerYonedaTests.nonsplitRow_shortExact.mono_f
  have hk : IsLimit (KernelFork.ofι inclusion row.zero) := by
    apply evaluationJointlyReflectsLimits
    intro i
    apply (KernelFork.isLimitMapConeEquiv ..).2
    fin_cases i <;>
      exact ArrowIntegerYonedaTests.nonsplitRow_shortExact.exact.fIsKernel
  refine { exact := row.exact_of_f_is_kernel hk
           mono_f := mono_of_isLimit_fork hk
           epi_g := ?_ }
  haveI : ∀ i : I, Epi (quotient.app i) := by
    intro i
    fin_cases i <;> exact ArrowIntegerYonedaTests.nonsplitRow_shortExact.epi_g
  exact NatTrans.epi_of_epi_app _

def diagramClass : Ext.{1} A A 1 := row_shortExact.extClass

abbrev reader (i : I) :=
  DiagramSectionExt.extRetraction Base projection (pick i) (sectionIso i) X X 1

theorem readers_eq : reader 0 diagramClass = reader 1 diagramClass :=
  DiagramSectionExt.extRetraction_eq_of_section_map Base projection
    (pick 0) (pick 1) (sectionIso 0) (sectionIso 1) sectionMap sectionMap_over_projection
    X X 1 diagramClass

private theorem evaluation_retraction_hom (i : I) :
    pointEvaluation.map ((DiagramSectionExt.retractionIso Base projection
      (pick i) (sectionIso i)).hom.app X) = 𝟙 Two := by
  simp [pointEvaluation, X, DiagramSectionExt.retractionIso]

private theorem evaluation_retraction_inv (i : I) :
    pointEvaluation.map ((DiagramSectionExt.retractionIso Base projection
      (pick i) (sectionIso i)).inv.app X) = 𝟙 Two := by
  simp [pointEvaluation, X, DiagramSectionExt.retractionIso]

theorem evaluated_reader (i : I) :
    (reader i diagramClass).mapExactFunctor pointEvaluation = ArrowIntegerYonedaTests.baseClass := by
  rw [DiagramSectionExt.extRetraction_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
    evaluation_retraction_inv, evaluation_retraction_hom, Ext.mk₀_id_comp,
    Ext.comp_mk₀_id, ← Ext.comp_mapExactFunctor]
  change diagramClass.mapExactFunctor ((evaluation I Base).obj i) =
    ArrowIntegerYonedaTests.baseClass
  rw [diagramClass, Ext.mapExactFunctor_extClass]
  fin_cases i <;> rfl

theorem reader_zero_ne_zero : reader 0 diagramClass ≠ 0 := by
  intro h
  have he := congrArg (Ext.mapExactFunctor pointEvaluation) h
  rw [evaluated_reader, Ext.mapExactFunctor_zero] at he
  exact ArrowIntegerYonedaTests.baseClass_ne_zero he

theorem diagramClass_ne_zero : diagramClass ≠ 0 := by
  intro h
  have hr := congrArg (reader 0) h
  rw [map_zero] at hr
  exact reader_zero_ne_zero hr

example : tripleFour.hom (1 : ZMod 4) = 3 ∧ tripleFour ≠ 𝟙 Four ∧
    diagramClass ≠ 0 ∧ reader 0 diagramClass = reader 1 diagramClass ∧
    (reader 0 diagramClass).mapExactFunctor pointEvaluation = ArrowIntegerYonedaTests.baseClass ∧
    reader 0 diagramClass ≠ 0 :=
  ⟨tripleFour_one, tripleFour_ne_id, diagramClass_ne_zero, readers_eq,
    evaluated_reader 0, reader_zero_ne_zero⟩

end DiagramSectionChoiceTests
