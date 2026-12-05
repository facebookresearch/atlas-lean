/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Abelian.Ext.DiagramSectionRetraction
import MathlibExtTest.CategoryTheory.Abelian.Ext.DiagramSectionRetractionTests
import Mathlib.CategoryTheory.Discrete.Basic

meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-!
# A morphism of index sections is needed for reader independence

The two-point discrete index has no morphism from its first section to its
second. A diagram of extensions uses the nonsplit rational loop extension at
the first point and a split extension at the second. The first reader
recovers the nonzero class and the second recovers zero. Thus an index
section alone does not make the reader independent of its choice.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

namespace DiagramSectionChoiceMissingMapTests

abbrev Base := DiagramSectionRetractionTests.LoopDiagrams
abbrev A : Base := DiagramSectionRetractionTests.A
abbrev I := Discrete (Fin 2)
abbrev J := Fin 1
abbrev IndexDiagrams := I ⥤ Base
abbrev PointDiagrams := J ⥤ Base
abbrev projection : I ⥤ J := (Functor.const I).obj (0 : J)
abbrev pick (i : Fin 2) : J ⥤ I := (Functor.const J).obj (Discrete.mk i)
abbrev X : PointDiagrams := (Functor.const J).obj A
abbrev inflation : PointDiagrams ⥤ IndexDiagrams :=
  (Functor.whiskeringLeft I J Base).obj projection
abbrev B : IndexDiagrams := inflation.obj X
abbrev pointEvaluation : PointDiagrams ⥤ Base := (evaluation J Base).obj 0

private instance : HasExt.{1} Base := HasExt.standard _
private instance : HasExt.{1} IndexDiagrams := HasExt.standard _
private instance : HasExt.{1} PointDiagrams := HasExt.standard _

def sectionIso (i : Fin 2) : pick i ⋙ projection ≅ 𝟭 J :=
  NatIso.ofComponents (fun j => eqToIso (Subsingleton.elim _ _))
    (by intros; exact Subsingleton.elim _ _)

theorem no_section_map : ¬ Nonempty (pick 0 ⟶ pick 1) := by
  rintro ⟨α⟩
  have h := Discrete.eq_of_hom (α.app (0 : J))
  exact (by decide : (0 : Fin 2) ≠ 1) h

def middleFamily (i : Fin 2) : Base :=
  if i = 0 then DiagramSectionRetractionTests.middle 1 else A ⊞ A

def inclusionFamily (i : Fin 2) : A ⟶ middleFamily i := by
  fin_cases i
  · exact DiagramSectionRetractionTests.loopInclusion 1
  · exact biprod.inl

def quotientFamily (i : Fin 2) : middleFamily i ⟶ A := by
  fin_cases i
  · exact DiagramSectionRetractionTests.loopQuotient 1
  · exact biprod.snd

def middle : IndexDiagrams := Discrete.functor middleFamily
def inclusion : B ⟶ middle := Discrete.natTrans (fun i => inclusionFamily i.as)
def quotient : middle ⟶ B := Discrete.natTrans (fun i => quotientFamily i.as)

def row : ShortComplex IndexDiagrams := ShortComplex.mk inclusion quotient (by
  ext i
  rcases i with ⟨i⟩
  fin_cases i
  · exact (DiagramSectionRetractionTests.loopRow 1).zero
  · exact biprod.inl_snd)

def splitRow : ShortComplex Base := ShortComplex.mk (biprod.inl : A ⟶ A ⊞ A) biprod.snd
  (by simp)
def splitData : splitRow.Splitting := ShortComplex.Splitting.ofHasBinaryBiproduct A A

theorem row_shortExact : row.ShortExact := by
  haveI : Mono (DiagramSectionRetractionTests.loopInclusion 1) :=
    (DiagramSectionRetractionTests.loopRow_shortExact 1).mono_f
  have hk : IsLimit (KernelFork.ofι inclusion row.zero) := by
    apply evaluationJointlyReflectsLimits
    intro i
    apply (KernelFork.isLimitMapConeEquiv ..).2
    rcases i with ⟨i⟩
    fin_cases i
    · exact (DiagramSectionRetractionTests.loopRow_shortExact 1).exact.fIsKernel
    · exact splitData.shortExact.exact.fIsKernel
  refine { exact := row.exact_of_f_is_kernel hk
           mono_f := mono_of_isLimit_fork hk
           epi_g := ?_ }
  haveI : ∀ i : I, Epi (quotient.app i) := by
    rintro ⟨i⟩
    fin_cases i
    · exact (DiagramSectionRetractionTests.loopRow_shortExact 1).epi_g
    · infer_instance
  exact NatTrans.epi_of_epi_app _

def diagramClass : Ext.{1} B B 1 := row_shortExact.extClass
abbrev reader (i : Fin 2) :=
  DiagramSectionExt.extRetraction Base projection (pick i) (sectionIso i) X X 1

private theorem evaluation_retraction_hom (i : Fin 2) :
    pointEvaluation.map ((DiagramSectionExt.retractionIso Base projection
      (pick i) (sectionIso i)).hom.app X) = 𝟙 A := by
  simp [pointEvaluation, X, DiagramSectionExt.retractionIso]

private theorem evaluation_retraction_inv (i : Fin 2) :
    pointEvaluation.map ((DiagramSectionExt.retractionIso Base projection
      (pick i) (sectionIso i)).inv.app X) = 𝟙 A := by
  simp [pointEvaluation, X, DiagramSectionExt.retractionIso]

private theorem evaluated_reader (i : Fin 2) :
    (reader i diagramClass).mapExactFunctor pointEvaluation =
      (row_shortExact.map_of_exact ((evaluation I Base).obj (Discrete.mk i))).extClass := by
  rw [DiagramSectionExt.extRetraction_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
    evaluation_retraction_inv, evaluation_retraction_hom, Ext.mk₀_id_comp,
    Ext.comp_mk₀_id, ← Ext.comp_mapExactFunctor]
  change diagramClass.mapExactFunctor ((evaluation I Base).obj (Discrete.mk i)) = _
  rw [diagramClass, Ext.mapExactFunctor_extClass]

theorem first_reader_recovers_nonzero :
    (reader 0 diagramClass).mapExactFunctor pointEvaluation =
      DiagramSectionRetractionTests.loopClass 1 := by
  rw [evaluated_reader]
  rfl

theorem second_reader_recovers_zero :
    (reader 1 diagramClass).mapExactFunctor pointEvaluation = 0 := by
  rw [evaluated_reader]
  change splitData.shortExact.extClass = 0
  have h := splitData.shortExact.comp_extClass
  calc
    splitData.shortExact.extClass =
        (Ext.mk₀ (𝟙 A)).comp splitData.shortExact.extClass (zero_add 1) :=
      (Ext.mk₀_id_comp _).symm
    _ = ((Ext.mk₀ splitData.s).comp (Ext.mk₀ splitRow.g) (zero_add 0)).comp
        splitData.shortExact.extClass (zero_add 1) := by
      rw [Ext.mk₀_comp_mk₀, splitData.s_g]
    _ = 0 := by rw [Ext.comp_assoc_of_second_deg_zero, h, Ext.comp_zero]

theorem readers_differ : reader 0 diagramClass ≠ reader 1 diagramClass := by
  intro h
  have he := congrArg (Ext.mapExactFunctor pointEvaluation) h
  rw [first_reader_recovers_nonzero, second_reader_recovers_zero] at he
  exact DiagramSectionRetractionTests.loopClass_ne_zero 1 (by norm_num) he

theorem diagramClass_ne_zero : diagramClass ≠ 0 := by
  intro h
  have he := congrArg (fun z => (reader 0 z).mapExactFunctor pointEvaluation) h
  rw [first_reader_recovers_nonzero, map_zero, Ext.mapExactFunctor_zero] at he
  exact DiagramSectionRetractionTests.loopClass_ne_zero 1 (by norm_num) he

example : (¬ Nonempty (pick 0 ⟶ pick 1)) ∧ diagramClass ≠ 0 ∧
    (reader 0 diagramClass).mapExactFunctor pointEvaluation =
      DiagramSectionRetractionTests.loopClass 1 ∧
    (reader 1 diagramClass).mapExactFunctor pointEvaluation = 0 ∧
    reader 0 diagramClass ≠ reader 1 diagramClass :=
  ⟨no_section_map, diagramClass_ne_zero, first_reader_recovers_nonzero,
    second_reader_recovers_zero, readers_differ⟩

end DiagramSectionChoiceMissingMapTests
