/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveSourceCoefficientWindow
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-!
# A projective source with a genuine positive target obstruction

The regular `Z/4` module is projective in the source category. Its exact
forgetful image is the additive group `Z/4`, which is not projective: the
literal nonsplit row `Z/2 → Z/8 → Z/4` supplies a nonzero native Ext-one
class. Positive source Ext vanishes, so this class gives a nonzero mixed
coefficient quotient before transport.

The actual source row `Z/2 → Z/4 → Z/2` gives an exact quotient window.
Its first positive map takes the obstruction to a nonzero class, while its
next map kills that class. This is earned from native Ext exactness and
actual source lifts. Multiplication by three is a nonidentity coefficient
on the regular module and acts as identity at the `Z/2` target; the next
coefficient multiplication by two kills the class. No projectivity of the
target image or preservation of projectives is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian
open CategoryTheory.Abelian.Ext.FunctorImageCokernel

namespace ProjectiveSourcePositiveCokernelTests

private abbrev R := ZMod 4
private abbrev C := ModuleCat.{0} R
private abbrev D := AddCommGrpCat.{0}
private abbrev F : C ⥤ D := forget₂ C D
private abbrev X : C := ModuleCat.of R R
private def φ : R →+* ZMod 2 := ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)
private abbrev Two : C := (ModuleCat.restrictScalars φ).obj (ModuleCat.of (ZMod 2) (ZMod 2))
private abbrev Eight : D := AddCommGrpCat.of (ZMod 8)
private instance : HasExt.{1} D := HasExt.standard _
private def α : F ⟶ F := (3 : ℤ) • 𝟙 F
private def β : F ⟶ F := (2 : ℤ) • 𝟙 F

private def inclusionAdd : ZMod 2 →+ R :=
  ZMod.lift 2 ⟨2 • Int.castAddHom R, by decide⟩
private def inclusion : Two ⟶ X := ModuleCat.ofHom
  { toFun := inclusionAdd
    map_add' := inclusionAdd.map_add
    map_smul' a z := by fin_cases a <;> fin_cases z <;> decide }
private def reduction : X ⟶ Two := ModuleCat.ofHom
  { toFun := φ
    map_add' := φ.map_add
    map_smul' a z := φ.map_mul a z }

private theorem inclusion_one : inclusion.hom (1 : ZMod 2) = (2 : R) := by
  change inclusionAdd (1 : ZMod 2) = 2
  rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl, inclusionAdd, ZMod.lift_coe]
  decide
private theorem reduction_one : reduction.hom (1 : R) = (1 : ZMod 2) := φ.map_one
private theorem reduction_two : reduction.hom (2 : R) = (0 : ZMod 2) := by decide
private theorem reduction_three : reduction.hom (3 : R) = (1 : ZMod 2) := by decide

private def sourceRow : ShortComplex C := ShortComplex.mk inclusion reduction (by
  ext z
  fin_cases z
  · simp
  · exact (congrArg reduction.hom inclusion_one).trans reduction_two)

private theorem sourceRow_shortExact : sourceRow.ShortExact where
  mono_f := (ModuleCat.mono_iff_injective inclusion).mpr (by
    intro z w h
    fin_cases z <;> fin_cases w
    · rfl
    · have hz : (0 : R) = 2 := inclusion.hom.map_zero.symm.trans (h.trans inclusion_one)
      exact False.elim ((by decide : (0 : R) ≠ 2) hz)
    · have hz : (2 : R) = 0 := inclusion_one.symm.trans (h.trans inclusion.hom.map_zero)
      exact False.elim ((by decide : (2 : R) ≠ 0) hz)
    · rfl)
  epi_g := (ModuleCat.epi_iff_surjective reduction).mpr (ZMod.castHom_surjective (by norm_num : 2 ∣ 4))
  exact := by
    rw [sourceRow.exact_iff_of_hasForget]
    intro z hz
    fin_cases z
    · exact ⟨0, inclusion.hom.map_zero⟩
    · exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) (reduction_one.symm.trans hz))
    · exact ⟨1, inclusion_one⟩
    · exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) (reduction_three.symm.trans hz))

private def inclusionEightAdd : ZMod 2 →+ ZMod 8 :=
  ZMod.lift 2 ⟨4 • Int.castAddHom (ZMod 8), by decide⟩
private def inclusionEight : F.obj Two ⟶ Eight := AddCommGrpCat.ofHom inclusionEightAdd
private def reductionEight : Eight ⟶ F.obj X :=
  AddCommGrpCat.ofHom (ZMod.castHom (by norm_num : 4 ∣ 8) R).toAddMonoidHom

private theorem inclusionEight_one : inclusionEight.hom (1 : ZMod 2) = (4 : ZMod 8) := by
  change inclusionEightAdd (1 : ZMod 2) = 4
  rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl, inclusionEightAdd, ZMod.lift_coe]
  decide

private def targetRow : ShortComplex D := ShortComplex.mk inclusionEight reductionEight (by
  ext z
  fin_cases z
  · simp
  · rw [ConcreteCategory.comp_apply, inclusionEight_one]
    decide)

private theorem targetRow_shortExact : targetRow.ShortExact where
  mono_f := (AddCommGrpCat.mono_iff_injective inclusionEight).mpr (by
    intro z w h
    fin_cases z <;> fin_cases w
    · rfl
    · have hz : (0 : ZMod 8) = 4 := inclusionEight.hom.map_zero.symm.trans (h.trans inclusionEight_one)
      exact False.elim ((by decide : (0 : ZMod 8) ≠ 4) hz)
    · have hz : (4 : ZMod 8) = 0 := inclusionEight_one.symm.trans (h.trans inclusionEight.hom.map_zero)
      exact False.elim ((by decide : (4 : ZMod 8) ≠ 0) hz)
    · rfl)
  epi_g := (AddCommGrpCat.epi_iff_surjective reductionEight).mpr (ZMod.castHom_surjective (by norm_num : 4 ∣ 8))
  exact := by
    rw [targetRow.exact_iff_of_hasForget]
    intro z hz
    fin_cases z
    · exact ⟨0, inclusionEight.hom.map_zero⟩
    · exact False.elim ((by decide : (1 : R) ≠ 0) hz)
    · exact False.elim ((by decide : (2 : R) ≠ 0) hz)
    · exact False.elim ((by decide : (3 : R) ≠ 0) hz)
    · exact ⟨1, inclusionEight_one⟩
    · exact False.elim ((by decide : (1 : R) ≠ 0) hz)
    · exact False.elim ((by decide : (2 : R) ≠ 0) hz)
    · exact False.elim ((by decide : (3 : R) ≠ 0) hz)

private theorem target_no_section (t : F.obj X ⟶ Eight) : t ≫ reductionEight ≠ 𝟙 (F.obj X) := by
  intro ht
  have hk := t.hom.map_nsmul (1 : R) 4
  rw [show (4 : ℕ) • (1 : R) = 0 by decide, t.hom.map_zero] at hk
  have hv := ConcreteCategory.congr_hom ht (1 : R)
  change reductionEight.hom (t.hom 1) = 1 at hv
  generalize t.hom (1 : R) = z at hk hv
  fin_cases z
  · exact (by decide : (0 : R) ≠ 1) hv
  · exact (by decide : (0 : ZMod 8) ≠ 4 • (1 : ZMod 8)) hk
  · exact (by decide : (2 : R) ≠ 1) hv
  · exact (by decide : (3 : R) ≠ 1) hv
  · exact (by decide : (0 : R) ≠ 1) hv
  · exact (by decide : (0 : ZMod 8) ≠ 4 • (5 : ZMod 8)) hk
  · exact (by decide : (2 : R) ≠ 1) hv
  · exact (by decide : (3 : R) ≠ 1) hv

private def obstruction : Ext.{1} (F.obj X) (F.obj Two) 1 := targetRow_shortExact.extClass

private theorem obstruction_nonzero : obstruction ≠ 0 := by
  intro h
  obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₃ targetRow_shortExact
    (X := F.obj X) (Ext.mk₀ (𝟙 (F.obj X))) (n₁ := 1) rfl
    (by simpa only [Ext.mk₀_id_comp] using h)
  obtain ⟨t, rfl⟩ := Ext.addEquiv₀.symm.surjective z
  have ht : t ≫ reductionEight = 𝟙 (F.obj X) := by
    apply Ext.addEquiv₀.symm.injective
    simpa only [Ext.mk₀_comp_mk₀] using hz
  exact target_no_section t ht

private theorem target_not_projective : ¬ Projective (F.obj X) := by
  intro hp
  haveI := hp
  exact obstruction_nonzero (Ext.eq_zero_of_projective obstruction)

private abbrev q : MixedCokernel α X Two 1 := obstruction

private theorem q_nonzero : q ≠ 0 := by
  intro h
  have hv := congrArg (mixedPositiveRead α X Two 0) h
  rw [mixedPositiveRead_mk, map_zero] at hv
  exact obstruction_nonzero hv

private theorem α_two_id : α.app Two = 𝟙 (F.obj Two) := by
  ext z
  change (3 : ℤ) • (z : ZMod 2) = z
  fin_cases z <;> decide
private theorem β_two_zero : β.app Two = 0 := by
  ext z
  change (2 : ℤ) • (z : ZMod 2) = 0
  fin_cases z <;> decide
private theorem α_nonidentity : α ≠ 𝟙 F := by
  intro h
  have hx := ConcreteCategory.congr_hom (congrArg (fun η => η.app X) h) (1 : R)
  change (3 : ℤ) • (1 : R) = 1 at hx
  norm_num at hx

private abbrev ordinaryClass : Cokernel F X Two 1 := obstruction

private theorem coefficient_class_value : fromLeft α X Two 1 ordinaryClass = q := by
  rw [fromLeft_mk, α_two_id, Ext.comp_mk₀_id]

private theorem ordinaryClass_nonzero : ordinaryClass ≠ 0 := by
  intro h
  have hz := coefficient_class_value
  rw [h, map_zero] at hz
  exact q_nonzero hz.symm

private theorem β_nonidentity : β ≠ 𝟙 F := by
  intro h
  have hx := ConcreteCategory.congr_hom (congrArg (fun η => η.app X) h) (1 : R)
  change (2 : ℤ) • (1 : R) = 1 at hx
  norm_num at hx

private def sourceOfTarget (t : F.obj X ⟶ F.obj Two) : X ⟶ Two := ModuleCat.ofHom
  { toFun z := z • t.hom (1 : R)
    map_add' z w := add_smul z w _
    map_smul' z w := (mul_smul z w _).symm }

private theorem sourceOfTarget_map (t : F.obj X ⟶ F.obj Two) : F.map (sourceOfTarget t) = t := by
  apply AddCommGrpCat.ext
  intro z
  have hz : z = z.val • (1 : R) := by simp only [nsmul_eq_mul, ZMod.natCast_val, mul_one]
  have ht := t.hom.map_nsmul (1 : R) z.val
  rw [← hz] at ht
  change z • t.hom (1 : R) = t.hom z
  rw [← ZMod.natCast_val z, Nat.cast_smul_eq_nsmul, ← ht]

private theorem mapped_boundary_zero (t : F.obj X ⟶ F.obj Two) :
    (Ext.mk₀ t).comp (sourceRow_shortExact.map_of_exact F).extClass (zero_add 1) = 0 := by
  haveI := sourceRow_shortExact.epi_g
  let lift : X ⟶ X := Projective.factorThru (sourceOfTarget t) reduction
  have hl : F.map lift ≫ F.map reduction = t := by
    rw [← F.map_comp, Projective.factorThru_comp, sourceOfTarget_map]
  rw [← hl, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
    (sourceRow_shortExact.map_of_exact F).comp_extClass, Ext.comp_zero]

private theorem obstruction_inclusion_nonzero :
    obstruction.comp (Ext.mk₀ (F.map inclusion)) (add_zero 1) ≠ 0 := by
  intro h
  obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₁ (sourceRow_shortExact.map_of_exact F)
    obstruction h rfl
  obtain ⟨t, rfl⟩ := Ext.addEquiv₀.symm.surjective z
  rw [mapped_boundary_zero t] at hz
  exact obstruction_nonzero hz.symm

private abbrev qMiddle : MixedCokernel α X X 1 :=
  postFromSourceMixed α (X := X) (Ext.mk₀ inclusion) (add_zero 1) q

private theorem qMiddle_nonzero : qMiddle ≠ 0 := by
  intro h
  have hv := congrArg (mixedPositiveRead α X X 0) h
  rw [qMiddle, postFromSourceMixed_mk, mixedPositiveRead_mk, map_zero,
    Ext.mapExactFunctor_mk₀] at hv
  exact obstruction_inclusion_nonzero hv

private theorem next_map_zero :
    postFromSourceMixed α (X := X) (Ext.mk₀ reduction) (add_zero 1) qMiddle = 0 := by
  rw [qMiddle, postFromSourceMixed_mk, postFromSourceMixed_mk,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀, ← F.map_comp, sourceRow.zero, F.map_zero, Ext.mk₀_zero, Ext.comp_zero]
  rfl

private theorem next_coefficient_zero : extendRight α β X Two 1 q = 0 := by
  rw [extendRight_mk, β_two_zero, Ext.mk₀_zero, Ext.comp_zero]
  rfl

example : sourceRow.ShortExact ∧ targetRow.ShortExact ∧ obstruction ≠ 0 ∧
    ¬ Projective (F.obj X) ∧ q ≠ 0 ∧ mixedPositiveRead α X Two 0 q = obstruction ∧
    α ≠ 𝟙 F ∧ qMiddle ≠ 0 ∧
    postFromSourceMixed α (X := X) (Ext.mk₀ reduction) (add_zero 1) qMiddle = 0 ∧
    extendRight α β X Two 1 q = 0 ∧
    (covariantMixedWindow sourceRow_shortExact X α 1 2 rfl).Exact ∧
    ordinaryClass ≠ 0 ∧ fromLeft α X Two 1 ordinaryClass = q ∧ β ≠ 𝟙 F :=
  ⟨sourceRow_shortExact, targetRow_shortExact, obstruction_nonzero, target_not_projective,
    q_nonzero, mixedPositiveRead_mk α X Two 0 obstruction, α_nonidentity, qMiddle_nonzero,
    next_map_zero, next_coefficient_zero, covariantMixedWindow_projective_exact α X sourceRow_shortExact 1,
    ordinaryClass_nonzero, coefficient_class_value, β_nonidentity⟩

end ProjectiveSourcePositiveCokernelTests
