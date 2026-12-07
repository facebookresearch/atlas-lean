/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveSourceCoefficientWindow
import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientWindowGradedPrecomposition
import MathlibExt.CategoryTheory.Abelian.Ext.MixedInitialObstruction
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-!
# A nonzero coefficient snake boundary and failed first monicity

The literal nonsplit row `Z/2 → Z/4 → Z/2` is evaluated at the actual
projective source `Z`. Native universe lifting gives coefficient functors
from integer modules in universe zero to universe one. Multiplication by
two is the vertical coefficient map.

The degree-zero mixed quotient at `Z/2` contains a class read as one. Its
first row map sends it to zero, so the quotient row cannot be declared short
exact. Actual lifts one in `Z/4` and one in `Z/2` force the native normalized
snake boundary to this nonzero class. Multiplication by three is a second
nonidentity coefficient; its actual coefficient extension preserves the
readout through native connecting naturality.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian
open CategoryTheory.Abelian.Ext.FunctorImageCokernel

namespace TwoTorsionCoefficientSnakeTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev D := ModuleCat.{1} ℤ
private abbrev X : C := ModuleCat.of ℤ ℤ
private abbrev Two : C := ModuleCat.of ℤ (ZMod 2)
private abbrev Four : C := ModuleCat.of ℤ (ZMod 4)
private abbrev F : C ⥤ D := ModuleCat.uliftFunctor ℤ
private def α : F ⟶ F := (2 : ℤ) • 𝟙 F
private def β : F ⟶ F := (3 : ℤ) • 𝟙 F

private def inclusionAdd : ZMod 2 →+ ZMod 4 :=
  ZMod.lift 2 ⟨2 • Int.castAddHom (ZMod 4), by decide⟩
private def inclusion : Two ⟶ Four := ModuleCat.ofHom inclusionAdd.toIntLinearMap
private def reduction : Four ⟶ Two :=
  ModuleCat.ofHom (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toIntLinearMap
private def oneTwo : X ⟶ Two := ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap
private def oneFour : X ⟶ Four := ModuleCat.ofHom (Int.castAddHom (ZMod 4)).toIntLinearMap

private theorem inclusion_one : inclusion.hom (1 : ZMod 2) = (2 : ZMod 4) := by
  change inclusionAdd (1 : ZMod 2) = 2
  rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl, inclusionAdd, ZMod.lift_coe]
  decide

private theorem reduction_one : reduction.hom (1 : ZMod 4) = (1 : ZMod 2) := by
  exact map_one _
private theorem reduction_two : reduction.hom (2 : ZMod 4) = (0 : ZMod 2) := by decide
private theorem reduction_three : reduction.hom (3 : ZMod 4) = (1 : ZMod 2) := by decide

private def row : ShortComplex C := ShortComplex.mk inclusion reduction (by
  ext z
  fin_cases z
  · simp
  · simpa only [ConcreteCategory.comp_apply, inclusion_one] using reduction_two)

private theorem row_shortExact : row.ShortExact where
  mono_f := (ModuleCat.mono_iff_injective inclusion).mpr (by
    intro x y h
    fin_cases x <;> fin_cases y
    · rfl
    · have hc : (0 : ZMod 4) = 2 := inclusion.hom.map_zero.symm.trans (h.trans inclusion_one)
      exact False.elim ((by decide : (0 : ZMod 4) ≠ 2) hc)
    · have hc : (2 : ZMod 4) = 0 := inclusion_one.symm.trans (h.trans inclusion.hom.map_zero)
      exact False.elim ((by decide : (2 : ZMod 4) ≠ 0) hc)
    · rfl)
  epi_g := (ModuleCat.epi_iff_surjective reduction).mpr (ZMod.castHom_surjective (by norm_num : 2 ∣ 4))
  exact := by
    rw [row.exact_iff_of_hasForget]
    intro z hz
    fin_cases z
    · exact ⟨0, inclusion.hom.map_zero⟩
    · exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) (reduction_one.symm.trans hz))
    · exact ⟨1, inclusion_one⟩
    · exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) (reduction_three.symm.trans hz))

private theorem no_section (t : Two ⟶ Four) : t ≫ reduction ≠ 𝟙 Two := by
  intro ht
  have h₂ := t.hom.map_add (1 : ZMod 2) 1
  rw [show (1 : ZMod 2) + 1 = 0 by decide, t.hom.map_zero] at h₂
  have hv := ConcreteCategory.congr_hom ht (1 : ZMod 2)
  change reduction.hom (t.hom 1) = 1 at hv
  generalize t.hom (1 : ZMod 2) = z at h₂ hv
  fin_cases z
  · exact (by decide : (0 : ZMod 2) ≠ 1) (reduction.hom.map_zero.symm.trans hv)
  · exact (by decide : (0 : ZMod 4) ≠ 1 + 1) h₂
  · exact (by decide : (0 : ZMod 2) ≠ 1) (reduction_two.symm.trans hv)
  · exact (by decide : (0 : ZMod 4) ≠ 3 + 3) h₂

private theorem α_two_zero : α.app Two = 0 := by
  ext z
  rcases z with ⟨z⟩
  change (2 : ℤ) • (z : ZMod 2) = 0
  fin_cases z <;> decide

private theorem β_two_id : β.app Two = 𝟙 (F.obj Two) := by
  ext z
  rcases z with ⟨z⟩
  change (3 : ℤ) • (z : ZMod 2) = z
  fin_cases z <;> decide

private theorem β_nonidentity : β ≠ 𝟙 F := by
  intro h
  have hc := congrArg (fun η => η.app Four) h
  have h₁ := ConcreteCategory.congr_hom hc (ULift.up (1 : ZMod 4))
  have hd := congrArg ULift.down h₁
  change (3 : ℤ) • (1 : ZMod 4) = 1 at hd
  norm_num at hd

private def rawReader : Ext.{1} (F.obj X) (F.obj Two) 0 →+ ZMod 2 :=
  (AddMonoidHom.mk' (fun f : F.obj X ⟶ F.obj Two =>
    (f.hom (ULift.up (1 : ℤ))).down) (by intros; rfl)).comp Ext.addEquiv₀.toAddMonoidHom

private def reader (η : F ⟶ F) (hη : η.app Two = 0) :
    MixedCokernel η X Two 0 →+ ZMod 2 :=
  mixedDesc η X Two 0 rawReader (by
    intro z
    rw [hη, Ext.mk₀_zero, Ext.comp_zero]
    exact rawReader.map_zero)

private abbrev q : MixedCokernel α X Two 0 := Ext.mk₀ (F.map oneTwo)

private theorem q_value : reader α α_two_zero q = (1 : ZMod 2) := by
  rw [reader, mixedDesc_mk]
  change ((Ext.addEquiv₀ (Ext.mk₀ (F.map oneTwo))).hom (ULift.up (1 : ℤ))).down = 1
  rw [show Ext.addEquiv₀ (Ext.mk₀ (F.map oneTwo)) = F.map oneTwo from
    AddEquiv.apply_symm_apply _ _]
  rfl

private theorem q_nonzero : q ≠ 0 := by
  intro h
  have hv := q_value
  rw [h, map_zero] at hv
  exact (by decide : (0 : ZMod 2) ≠ 1) hv

private theorem oneFour_reduction : oneFour ≫ reduction = oneTwo := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  exact reduction_one

private theorem oneTwo_inclusion : oneTwo ≫ inclusion = (2 : ℤ) • oneFour := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  exact inclusion_one

private theorem coefficient_square_value :
    F.map (oneTwo ≫ inclusion) = F.map oneFour ≫ α.app Four := by
  have hα : α.app Four = F.map ((2 : ℤ) • (𝟙 Four : Four ⟶ Four)) := rfl
  rw [hα, ← F.map_comp, oneTwo_inclusion]
  apply congrArg F.map
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  rfl

private theorem q_first_map_zero :
    postFromSourceMixed α (X := X) (Ext.mk₀ inclusion) (add_zero 0) q = 0 := by
  rw [postFromSourceMixed_mk, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, ← F.map_comp]
  rw [coefficient_square_value]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨Ext.mk₀ oneFour, ?_⟩
  rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]

private theorem first_map_not_mono : ¬ Mono (covariantMixedMiddle α X row 0).f := by
  intro hm
  have hinj := (AddCommGrpCat.mono_iff_injective _).mp hm
  have hq : q = 0 := hinj (q_first_map_zero.trans (map_zero _).symm)
  exact q_nonzero hq

private abbrev snake := mixedHomSnake row_shortExact X α
private abbrev A := AddCommGrpCat.of (ULift.{1} ℤ)

private def sourceMiddle : A ⟶ snake.L₁.X₂ := AddCommGrpCat.ofHom
  { toFun k := k.down • ULift.up (Ext.mk₀ oneFour : Ext.{0} X Four 0)
    map_zero' := zero_zsmul _
    map_add' k l := by change (k.down + l.down) • _ = _; simp only [add_zsmul] }
private def sourceLast : A ⟶ snake.L₁.X₃ := AddCommGrpCat.ofHom
  { toFun k := k.down • ULift.up (Ext.mk₀ oneTwo : Ext.{0} X Two 0)
    map_zero' := zero_zsmul _
    map_add' k l := by change (k.down + l.down) • _ = _; simp only [add_zsmul] }
private def targetFirst : A ⟶ snake.L₂.X₁ := AddCommGrpCat.ofHom
  { toFun k := k.down • ULift.up (Ext.mk₀ (F.map oneTwo) : Ext.{1} (F.obj X) (F.obj Two) 0)
    map_zero' := zero_zsmul _
    map_add' k l := by change (k.down + l.down) • _ = _; simp only [add_zsmul] }

private theorem sourceLast_kernel : sourceLast ≫ snake.v₁₂.τ₃ = 0 := by
  apply AddCommGrpCat.ext
  intro k
  change snake.v₁₂.τ₃.hom (k.down • ULift.up (Ext.mk₀ oneTwo)) = 0
  rw [map_zsmul]
  change k.down • ULift.up
    (((Ext.mk₀ oneTwo).mapExactFunctor F).comp (Ext.mk₀ (α.app Two)) (add_zero 0)) = 0
  rw [α_two_zero, Ext.mk₀_zero, Ext.comp_zero]
  exact zsmul_zero _

private def kernelGenerator : A ⟶ snake.L₀.X₃ :=
  snake.h₀τ₃.lift (KernelFork.ofι sourceLast sourceLast_kernel)

private theorem kernelGenerator_projection : kernelGenerator ≫ snake.v₀₁.τ₃ = sourceLast :=
  snake.h₀τ₃.fac _ WalkingParallelPair.zero

private theorem middle_lift : sourceMiddle ≫ snake.L₁.g = kernelGenerator ≫ snake.v₀₁.τ₃ := by
  rw [kernelGenerator_projection]
  apply AddCommGrpCat.ext
  intro k
  change snake.L₁.g.hom (k.down • ULift.up (Ext.mk₀ oneFour)) =
    k.down • ULift.up (Ext.mk₀ oneTwo)
  rw [map_zsmul]
  apply congrArg (fun z => k.down • z)
  apply ULift.ext
  change (Ext.mk₀ oneFour).comp (Ext.mk₀ reduction) (add_zero 0) = Ext.mk₀ oneTwo
  rw [Ext.mk₀_comp_mk₀, oneFour_reduction]

private theorem first_lift : targetFirst ≫ snake.L₂.f = sourceMiddle ≫ snake.v₁₂.τ₂ := by
  apply AddCommGrpCat.ext
  intro k
  change snake.L₂.f.hom (k.down • ULift.up (Ext.mk₀ (F.map oneTwo))) =
    snake.v₁₂.τ₂.hom (k.down • ULift.up (Ext.mk₀ oneFour))
  rw [map_zsmul, map_zsmul]
  apply congrArg (fun z => k.down • z)
  apply ULift.ext
  change (Ext.mk₀ (F.map oneTwo)).comp (Ext.mk₀ (F.map inclusion)) (add_zero 0) =
    ((Ext.mk₀ oneFour).mapExactFunctor F).comp (Ext.mk₀ (α.app Four)) (add_zero 0)
  rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, ← F.map_comp]
  exact congrArg Ext.mk₀ coefficient_square_value

private theorem boundary_class :
    (mixedHomSnakeBoundary row_shortExact X α).hom
      (kernelGenerator.hom (ULift.up (1 : ℤ))) = ULift.up q := by
  have h := ConcreteCategory.congr_hom
    (mixedHomSnakeBoundary_lift row_shortExact X α kernelGenerator sourceMiddle targetFirst
      middle_lift first_lift) (ULift.up (1 : ℤ))
  simpa only [ConcreteCategory.comp_apply, targetFirst, one_zsmul] using h

private theorem boundary_value : reader α α_two_zero
    ((mixedHomSnakeBoundary row_shortExact X α).hom
      (kernelGenerator.hom (ULift.up (1 : ℤ)))).down = (1 : ZMod 2) := by
  rw [boundary_class]
  exact q_value

private theorem composite_two_zero : (α ≫ β).app Two = 0 := by
  rw [NatTrans.comp_app, α_two_zero, CategoryTheory.Limits.zero_comp]
private abbrev qβ : MixedCokernel (α ≫ β) X Two 0 := Ext.mk₀ (F.map oneTwo)

private theorem coefficient_value :
    reader (α ≫ β) composite_two_zero (extendRight α β X Two 0 q) = (1 : ZMod 2) := by
  rw [extendRight_mk, β_two_id, Ext.comp_mk₀_id, reader, mixedDesc_mk]
  exact q_value

private theorem boundary_nonzero : mixedHomSnakeBoundary row_shortExact X α ≠ 0 := by
  intro h
  exact first_map_not_mono ((covariantMixedMiddle_first_mono_iff row_shortExact X α).2 h)

private def sourceClass : Ext.{0} Two Two 1 := row_shortExact.extClass
private def mappedClass : Ext.{1} (F.obj Two) (F.obj Two) 1 := sourceClass.mapExactFunctor F

private theorem mappedClass_nonzero : mappedClass ≠ 0 := by
  intro h
  have hz : (row_shortExact.map_of_exact F).extClass = 0 := by
    simpa only [mappedClass, sourceClass, Ext.mapExactFunctor_extClass] using h
  obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₃ (row_shortExact.map_of_exact F)
    (X := F.obj Two) (Ext.mk₀ (𝟙 (F.obj Two))) (n₁ := 1) rfl
    (by simpa only [Ext.mk₀_id_comp] using hz)
  obtain ⟨t, rfl⟩ := Ext.addEquiv₀.symm.surjective z
  have ht : t ≫ F.map reduction = 𝟙 (F.obj Two) := by
    apply Ext.addEquiv₀.symm.injective
    simpa only [Ext.mk₀_comp_mk₀] using hz
  have hs : F.preimage t ≫ reduction = 𝟙 Two := by
    apply F.map_injective
    rw [F.map_comp, F.map_preimage, F.map_id]
    exact ht
  exact no_section (F.preimage t) hs

private def positiveReader : MixedCokernel α Two Two 1 →+
    Ext.{1} (F.obj Two) (F.obj Two) 1 :=
  mixedDesc α Two Two 1 (AddMonoidHom.id _) (by
    intro z
    rw [α_two_zero, Ext.mk₀_zero, Ext.comp_zero]
    rfl)
private abbrev qTwo₀ : MixedCokernel α Two Two 0 := Ext.mk₀ (𝟙 (F.obj Two))
private abbrev qTwo₁ : MixedCokernel α Two Two 1 := mappedClass

private theorem qTwo₁_nonzero : qTwo₁ ≠ 0 := by
  intro h
  have hz := congrArg positiveReader h
  change mappedClass = 0 at hz
  exact mappedClass_nonzero hz

private theorem positive_precomposition :
    preFromSourceMixed α (Y := Two) sourceClass (n := 0) (add_zero 1) qTwo₀ = qTwo₁ := by
  rw [preFromSourceMixed_mk, Ext.comp_mk₀_id]

private theorem graded_window_value :
    ((covariantMixedWindowGradedPrecomposition α sourceClass row_shortExact 0).app 0).hom
      qTwo₀ = qTwo₁ := positive_precomposition

example : row.ShortExact ∧ (∀ t : Two ⟶ Four, t ≫ reduction ≠ 𝟙 Two) ∧
    q ≠ 0 ∧ reader α α_two_zero q = (1 : ZMod 2) ∧
    postFromSourceMixed α (X := X) (Ext.mk₀ inclusion) (add_zero 0) q = 0 ∧
    ¬ Mono (covariantMixedMiddle α X row 0).f ∧
    (covariantMixedWindow row_shortExact X α 0 1 rfl).Exact ∧
    β ≠ 𝟙 F ∧
    reader α α_two_zero ((mixedHomSnakeBoundary row_shortExact X α).hom
      (kernelGenerator.hom (ULift.up (1 : ℤ)))).down = (1 : ZMod 2) ∧
    reader (α ≫ β) composite_two_zero (extendRight α β X Two 0 q) = (1 : ZMod 2) ∧
    mixedHomSnakeBoundary row_shortExact X α ≠ 0 ∧ qTwo₁ ≠ 0 ∧
    ((covariantMixedWindowGradedPrecomposition α sourceClass row_shortExact 0).app 0).hom
      qTwo₀ = qTwo₁ :=
  ⟨row_shortExact, no_section, q_nonzero, q_value, q_first_map_zero, first_map_not_mono,
    covariantMixedWindow_projective_exact α X row_shortExact 0, β_nonidentity,
    boundary_value, coefficient_value, boundary_nonzero, qTwo₁_nonzero, graded_window_value⟩

end TwoTorsionCoefficientSnakeTests
