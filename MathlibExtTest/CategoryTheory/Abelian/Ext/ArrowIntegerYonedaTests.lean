/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Abelian.Ext.ArrowVertexYonedaProduct
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Data.ZMod.Basic

meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-!
# An actual degree-two diagram Yoneda class

The native Ext¹ class of `Z/2 → Z/4 → Z/2` is nonzero before the diagram
comparison is used. Its target-vertex inflation, composed after the
actual vertex Ext¹ class, gives a nonzero diagram Ext² class. The native
split row `Z/3 → Z/3 ⊞ Z/2 → Z/2` gives the zero control. No desired Ext
coordinate, comparison isomorphism or nonzero outcome is an input.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian
open CategoryTheory.ArrowVertex

namespace ArrowIntegerYonedaTests

abbrev Base := ModuleCat.{0} ℤ
abbrev Two : Base := ModuleCat.of ℤ (ZMod 2)
abbrev Three : Base := ModuleCat.of ℤ (ZMod 3)
abbrev Four : Base := ModuleCat.of ℤ (ZMod 4)
local instance : HasExt.{1} (Diagrams Base) := HasExt.standard _

private def inclusionAdd : ZMod 2 →+ ZMod 4 :=
  ZMod.lift 2 ⟨2 • Int.castAddHom (ZMod 4), by decide⟩

def inclusion : Two ⟶ Four := ModuleCat.ofHom inclusionAdd.toIntLinearMap
def quotient : Four ⟶ Two :=
  ModuleCat.ofHom (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toIntLinearMap

theorem inclusion_one : inclusion.hom (1 : ZMod 2) = (2 : ZMod 4) := by
  change inclusionAdd (1 : ZMod 2) = (2 : ZMod 4)
  rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl, inclusionAdd, ZMod.lift_coe]
  decide

theorem quotient_one : quotient.hom (1 : ZMod 4) = (1 : ZMod 2) := by
  change ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (1 : ZMod 4) = 1
  exact map_one _

theorem quotient_two : quotient.hom (2 : ZMod 4) = (0 : ZMod 2) := by
  change ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (2 : ZMod 4) = 0
  decide

theorem quotient_three : quotient.hom (3 : ZMod 4) = (1 : ZMod 2) := by
  change ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (3 : ZMod 4) = 1
  decide

private theorem inclusion_mono : Mono inclusion :=
  (ModuleCat.mono_iff_injective inclusion).mpr (by
    intro x y h
    fin_cases x <;> fin_cases y
    · rfl
    · have he : (0 : ZMod 4) = 2 :=
        inclusion.hom.map_zero.symm.trans (h.trans inclusion_one)
      exact False.elim ((by decide : (0 : ZMod 4) ≠ 2) he)
    · have he : (2 : ZMod 4) = 0 :=
        inclusion_one.symm.trans (h.trans inclusion.hom.map_zero)
      exact False.elim ((by decide : (2 : ZMod 4) ≠ 0) he)
    · rfl)

private theorem quotient_epi : Epi quotient :=
  (ModuleCat.epi_iff_surjective quotient).mpr
    (ZMod.castHom_surjective (by norm_num : 2 ∣ 4))

def nonsplitRow : ShortComplex Base := ShortComplex.mk inclusion quotient (by
  ext x
  change quotient.hom (inclusion.hom x) = (0 : ZMod 2)
  fin_cases x
  · exact (congrArg quotient.hom inclusion.hom.map_zero).trans quotient.hom.map_zero
  · exact (congrArg quotient.hom inclusion_one).trans quotient_two)

theorem nonsplitRow_shortExact : nonsplitRow.ShortExact where
  exact := by
    rw [nonsplitRow.exact_iff_of_hasForget]
    change ∀ x : ZMod 4, quotient.hom x = 0 → ∃ y : ZMod 2, inclusion.hom y = x
    intro x hx
    fin_cases x
    · exact ⟨0, inclusion.hom.map_zero⟩
    · exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) (quotient_one.symm.trans hx))
    · exact ⟨1, inclusion_one⟩
    · exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) (quotient_three.symm.trans hx))
  mono_f := inclusion_mono
  epi_g := quotient_epi

theorem no_section (s : Two ⟶ Four) : s ≫ quotient ≠ 𝟙 Two := by
  intro hs
  have hk : (2 : ℕ) • s = 0 := by
    ext x
    change (2 : ℕ) • s.hom x = 0
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  have h2 := congrArg (fun f : Two ⟶ Four => f.hom (1 : ZMod 2)) hk
  have hv := congrArg (fun f : Two ⟶ Two => f.hom (1 : ZMod 2)) hs
  change (2 : ℕ) • s.hom (1 : ZMod 2) = 0 at h2
  change quotient.hom (s.hom (1 : ZMod 2)) = (1 : ZMod 2) at hv
  generalize s.hom (1 : ZMod 2) = z at h2 hv
  fin_cases z
  · exact (by decide : (0 : ZMod 2) ≠ 1) (quotient.hom.map_zero.symm.trans hv)
  · exact (by decide : (2 : ℕ) • (1 : ZMod 4) ≠ 0) h2
  · exact (by decide : (0 : ZMod 2) ≠ 1) (quotient_two.symm.trans hv)
  · exact (by decide : (2 : ℕ) • (3 : ZMod 4) ≠ 0) h2

def baseClass : Ext.{0} Two Two 1 := nonsplitRow_shortExact.extClass

theorem baseClass_ne_zero : baseClass ≠ 0 := by
  intro hz
  change nonsplitRow_shortExact.extClass = 0 at hz
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ nonsplitRow_shortExact
    (X := Two) (Ext.mk₀ (𝟙 Two)) (n₁ := 1) rfl
    ((Ext.mk₀_id_comp nonsplitRow_shortExact.extClass).trans hz)
  let s := Ext.addEquiv₀ x
  have hsClass : Ext.mk₀ s = x := Ext.mk₀_addEquiv₀_apply x
  apply no_section s
  apply (Ext.mk₀_bijective Two Two).injective
  calc
    Ext.mk₀ (s ≫ quotient) = (Ext.mk₀ s).comp (Ext.mk₀ quotient) (add_zero 0) :=
      (Ext.mk₀_comp_mk₀ s quotient).symm
    _ = x.comp (Ext.mk₀ nonsplitRow.g) (add_zero 0) := by rw [hsClass]; rfl
    _ = Ext.mk₀ (𝟙 Two) := hx

def diagramClass : Ext.{1} ((source Base).obj Two) ((target Base).obj Two) 2 :=
  vertexYonedaProduct Two Two 1 baseClass

theorem diagramClass_native_product : diagramClass =
    (sequence_shortExact Base Two).extClass.comp
      (baseClass.mapExactFunctor (target Base)) (by decide : 1 + 1 = 2) := rfl

theorem diagramClass_ne_zero : diagramClass ≠ 0 := by
  intro h
  apply baseClass_ne_zero
  apply (vertexYonedaProduct_injective Two Two 1)
  exact h.trans (map_zero (vertexYonedaProduct Two Two 1)).symm

theorem positive_coordinate_ne_zero : degreeShiftEquiv Two Two 1 diagramClass ≠ 0 := by
  intro h
  apply diagramClass_ne_zero
  apply (degreeShiftEquiv Two Two 1).injective
  exact h.trans (map_zero (degreeShiftEquiv Two Two 1)).symm

def splitRow : ShortComplex Base :=
  ShortComplex.mk (biprod.inl : Three ⟶ Three ⊞ Two) biprod.snd (by simp)

def splitData : splitRow.Splitting := ShortComplex.Splitting.ofHasBinaryBiproduct Three Two
def splitClass : Ext.{0} Two Three 1 := splitData.shortExact.extClass

theorem splitClass_eq_zero : splitClass = 0 := by
  have h := splitData.shortExact.comp_extClass
  have hs := congrArg Ext.mk₀ splitData.s_g
  calc
    splitClass = (Ext.mk₀ (𝟙 Two)).comp splitClass (zero_add 1) :=
      (Ext.mk₀_id_comp splitClass).symm
    _ = ((Ext.mk₀ splitData.s).comp (Ext.mk₀ splitRow.g) (zero_add 0)).comp
        splitClass (zero_add 1) := by rw [Ext.mk₀_comp_mk₀, hs]
    _ = 0 := by rw [Ext.comp_assoc_of_second_deg_zero, h, Ext.comp_zero]

def splitDiagramClass : Ext.{1} ((source Base).obj Two) ((target Base).obj Three) 2 :=
  vertexYonedaProduct Two Three 1 splitClass

theorem splitDiagramClass_eq_zero : splitDiagramClass = 0 := by
  rw [splitDiagramClass, splitClass_eq_zero, map_zero]

example : inclusion.hom (1 : ZMod 2) = (2 : ZMod 4) ∧
    (∀ s : Two ⟶ Four, s ≫ quotient ≠ 𝟙 Two) ∧ baseClass ≠ 0 ∧
    diagramClass = (sequence_shortExact Base Two).extClass.comp
      (baseClass.mapExactFunctor (target Base)) (by decide : 1 + 1 = 2) ∧
    diagramClass ≠ 0 ∧ degreeShiftEquiv Two Two 1 diagramClass ≠ 0 ∧
    splitClass = 0 ∧ splitDiagramClass = 0 :=
  ⟨inclusion_one, no_section, baseClass_ne_zero, diagramClass_native_product,
    diagramClass_ne_zero, positive_coordinate_ne_zero, splitClass_eq_zero,
    splitDiagramClass_eq_zero⟩

end ArrowIntegerYonedaTests
