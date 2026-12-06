/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelBivariantActions
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-!
# A genuine positive-degree coefficient quotient

The literal nonsplit row `Z/2 → Z/4 → Z/2` gives a nonzero native Ext-one
class. Constant inflation to two discrete points has diagonal image; taking
the first component of that class therefore gives a nonzero image quotient.
The class and its additive reader are constructed before any coefficient
transport.

Multiplication by three is a nonidentity natural coefficient transformation
on integer modules, witnessed on `Z/4`. On the actual `Z/2` endpoints it is
the identity. The bivariant quotient map consequently computes the same
nonzero Ext-one readout under the composite coefficient. A genuine source
degree-one action on the degree-zero first-component class is also computed;
its agreement with coefficient transport uses the new arbitrary-degree law.
This is a degree-one calculation, not a nonzero claim in every degree.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian
open CategoryTheory.Abelian.Ext.FunctorImageCokernel

namespace PositiveBivariantCoefficientTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev Two : C := ModuleCat.of ℤ (ZMod 2)
private abbrev Four : C := ModuleCat.of ℤ (ZMod 4)
private abbrev I := Discrete (Fin 2)
private abbrev D := I ⥤ C
private abbrev F : C ⥤ D := Functor.const I
private abbrev E (i : Fin 2) : D ⥤ C := (evaluation I C).obj (Discrete.mk i)

private instance : F.Additive where
  map_add {X Y f g} := by
    apply NatTrans.ext
    intro i
    rfl

private instance : HasExt.{1} D := HasExt.standard _

private def inclusionAdd : ZMod 2 →+ ZMod 4 :=
  ZMod.lift 2 ⟨2 • Int.castAddHom (ZMod 4), by decide⟩

private def inclusion : Two ⟶ Four := ModuleCat.ofHom inclusionAdd.toIntLinearMap

private def reduction : Four ⟶ Two :=
  ModuleCat.ofHom (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toIntLinearMap

private theorem inclusion_one : inclusion.hom (1 : ZMod 2) = (2 : ZMod 4) := by
  change inclusionAdd (1 : ZMod 2) = 2
  rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl, inclusionAdd, ZMod.lift_coe]
  decide

private theorem reduction_one : reduction.hom (1 : ZMod 4) = (1 : ZMod 2) := by
  change ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (1 : ZMod 4) = 1
  exact map_one _

private theorem reduction_two : reduction.hom (2 : ZMod 4) = (0 : ZMod 2) := by
  change ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (2 : ZMod 4) = 0
  decide

private theorem reduction_three : reduction.hom (3 : ZMod 4) = (1 : ZMod 2) := by
  change ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (3 : ZMod 4) = 1
  decide

private theorem inclusion_mono : Mono inclusion :=
  (ModuleCat.mono_iff_injective inclusion).mpr (by
    intro x y h
    fin_cases x <;> fin_cases y
    · rfl
    · have hc : (0 : ZMod 4) = 2 :=
        inclusion.hom.map_zero.symm.trans (h.trans inclusion_one)
      exact False.elim ((by decide : (0 : ZMod 4) ≠ 2) hc)
    · have hc : (2 : ZMod 4) = 0 :=
        inclusion_one.symm.trans (h.trans inclusion.hom.map_zero)
      exact False.elim ((by decide : (2 : ZMod 4) ≠ 0) hc)
    · rfl)

private theorem reduction_epi : Epi reduction :=
  (ModuleCat.epi_iff_surjective reduction).mpr
    (ZMod.castHom_surjective (by norm_num : 2 ∣ 4))

private def row : ShortComplex C := ShortComplex.mk inclusion reduction (by
  ext x
  change reduction.hom (inclusion.hom x) = (0 : ZMod 2)
  fin_cases x
  · exact (congrArg reduction.hom inclusion.hom.map_zero).trans reduction.hom.map_zero
  · exact (congrArg reduction.hom inclusion_one).trans reduction_two)

private theorem row_shortExact : row.ShortExact where
  exact := by
    rw [row.exact_iff_of_hasForget]
    change ∀ x : ZMod 4, reduction.hom x = 0 → ∃ y : ZMod 2, inclusion.hom y = x
    intro x hx
    fin_cases x
    · exact ⟨0, inclusion.hom.map_zero⟩
    · exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) (reduction_one.symm.trans hx))
    · exact ⟨1, inclusion_one⟩
    · exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) (reduction_three.symm.trans hx))
  mono_f := inclusion_mono
  epi_g := reduction_epi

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

private def β : Ext.{0} Two Two 1 := row_shortExact.extClass

private theorem β_nonzero : β ≠ 0 := by
  intro hβ
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ row_shortExact
    (X := Two) (Ext.mk₀ (𝟙 Two)) (n₁ := 1) rfl
    (by simpa only [Ext.mk₀_id_comp] using hβ)
  obtain ⟨t, rfl⟩ := Ext.addEquiv₀.symm.surjective x
  have ht : t ≫ reduction = 𝟙 Two := by
    apply Ext.addEquiv₀.symm.injective
    change Ext.mk₀ (t ≫ reduction) = Ext.mk₀ (𝟙 Two)
    simpa only [Ext.mk₀_comp_mk₀] using hx
  exact no_section t ht

private def firstComponent : F ⟶ F where
  app M := Discrete.natTrans (fun i => if i.as = 0 then 𝟙 M else 0)
  naturality {M N} f := by
    apply NatTrans.ext
    intro i
    by_cases hi : i.as = 0 <;> simp [hi]

private abbrev α : F ⟶ F := 𝟙 F
private def l : F ⟶ F := (3 : ℤ) • 𝟙 F
private abbrev r : F ⟶ F := l
private abbrev ω := bivariantCoefficient α l r

private theorem constant_eval (i : Fin 2) {M N : C} {n : ℕ} (z : Ext.{0} M N n) :
    (z.mapExactFunctor F : Ext.{1} (F.obj M) (F.obj N) n).mapExactFunctor (E i) = z := by
  have h : (z.mapExactFunctor (F ⋙ E i) : Ext.{0} M N n) = z := by
    simpa only [Functor.constCompEvaluationObj_hom_app, Ext.comp_mk₀_id,
      Ext.mk₀_id_comp, Ext.id_mapExactFunctor] using
      Ext.mapExactFunctor_comp_mk₀_natTransApp z
        (Functor.constCompEvaluationObj C (Discrete.mk i)).hom
  exact (Ext.comp_mapExactFunctor z F (E i)).symm.trans h

private def difference (n : ℕ) : Ext.{1} (F.obj Two) (F.obj Two) n →+ Ext.{0} Two Two n :=
  (E 0).mapExtAddHom (F.obj Two) (F.obj Two) n -
    (E 1).mapExtAddHom (F.obj Two) (F.obj Two) n

private theorem difference_source (η : F ⟶ F)
    (hη : (E 0).map (η.app Two) = (E 1).map (η.app Two))
    (n : ℕ) (z : Ext.{0} Two Two n) :
    difference n ((z.mapExactFunctor F).comp (Ext.mk₀ (η.app Two)) (add_zero n)) = 0 := by
  change ((z.mapExactFunctor F).comp (Ext.mk₀ (η.app Two)) (add_zero n)).mapExactFunctor (E 0) -
    ((z.mapExactFunctor F).comp (Ext.mk₀ (η.app Two)) (add_zero n)).mapExactFunctor (E 1) = 0
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
    constant_eval, constant_eval, hη, sub_self]

private def reader (η : F ⟶ F)
    (hη : (E 0).map (η.app Two) = (E 1).map (η.app Two)) (n : ℕ) :
    MixedCokernel η Two Two n →+ Ext.{0} Two Two n :=
  mixedDesc η Two Two n (difference n) (difference_source η hη n)

private theorem α_uniform : (E 0).map (α.app Two) = (E 1).map (α.app Two) := rfl
private theorem ω_uniform : (E 0).map (ω.app Two) = (E 1).map (ω.app Two) := rfl

private abbrev raw : Ext.{1} (F.obj Two) (F.obj Two) 1 :=
  (β.mapExactFunctor F).comp (Ext.mk₀ (firstComponent.app Two)) (add_zero 1)
private abbrev q : MixedCokernel α Two Two 1 := raw
private abbrev qω : MixedCokernel ω Two Two 1 := raw

private theorem raw_value : difference 1 raw = β := by
  change raw.mapExactFunctor (E 0) - raw.mapExactFunctor (E 1) = β
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, constant_eval, constant_eval]
  change β.comp (Ext.mk₀ (𝟙 Two)) (add_zero 1) -
    β.comp (Ext.mk₀ (0 : Two ⟶ Two)) (add_zero 1) = β
  rw [Ext.comp_mk₀_id, Ext.mk₀_zero, Ext.comp_zero, sub_zero]

private theorem q_nonzero : q ≠ 0 := by
  intro h
  have hv : reader α α_uniform 1 q = β := raw_value
  rw [h, map_zero] at hv
  exact β_nonzero hv.symm

private theorem qω_nonzero : qω ≠ 0 := by
  intro h
  have hv : reader ω ω_uniform 1 qω = β := raw_value
  rw [h, map_zero] at hv
  exact β_nonzero hv.symm

private theorem l_two : l.app Two = 𝟙 (F.obj Two) := by
  apply NatTrans.ext
  intro i
  ext x
  change (3 : ℤ) • (x : ZMod 2) = x
  fin_cases x <;> decide

private theorem l_nonidentity : l ≠ 𝟙 F := by
  intro h
  have hc := congrArg (fun η => (η.app Four).app (Discrete.mk (0 : Fin 2))) h
  have h₁ := ConcreteCategory.congr_hom hc (1 : ZMod 4)
  change (3 : ℤ) • (1 : ZMod 4) = 1 at h₁
  norm_num at h₁

private theorem bivariant_value : bivariantMap α l r Two Two 1 q = qω := by
  rw [bivariantMap_mk]
  simp only [r, l_two, Ext.mk₀_id_comp, Ext.comp_mk₀_id]

private abbrev q₀ : MixedCokernel α Two Two 0 := Ext.mk₀ (firstComponent.app Two)

private theorem positive_source_action : postFromSourceMixed α (X := Two) β (zero_add 1) q₀ = q := by
  rw [postFromSourceMixed_mk]
  have hn := Ext.mapExactFunctor_comp_mk₀_natTransApp β firstComponent
  exact congrArg (fun z => (z : MixedCokernel α Two Two 1)) hn.symm

private theorem transported_positive_action :
    postFromSourceMixed ω (X := Two) β (zero_add 1)
      (bivariantMap α l r Two Two 0 q₀) = qω := by
  have h := DFunLike.congr_fun
    (bivariantMap_postFromSource α l r (X := Two) β (zero_add 1)) q₀
  change bivariantMap α l r Two Two 1
    (postFromSourceMixed α (X := Two) β (zero_add 1) q₀) = _ at h
  rw [positive_source_action, bivariant_value] at h
  exact h.symm

example : row.ShortExact ∧ β ≠ 0 ∧ q ≠ 0 ∧ qω ≠ 0 ∧ l ≠ 𝟙 F ∧
    reader α α_uniform 1 q = β ∧ reader ω ω_uniform 1 qω = β ∧
    bivariantMap α l r Two Two 1 q = qω ∧
    postFromSourceMixed α (X := Two) β (zero_add 1) q₀ = q ∧
    postFromSourceMixed ω (X := Two) β (zero_add 1)
      (bivariantMap α l r Two Two 0 q₀) = qω :=
  ⟨row_shortExact, β_nonzero, q_nonzero, qω_nonzero, l_nonidentity,
    raw_value, raw_value, bivariant_value, positive_source_action, transported_positive_action⟩

end PositiveBivariantCoefficientTests
