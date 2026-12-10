/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveGradedEnd
import MathlibExt.CategoryTheory.Abelian.Ext.GradedTransport
import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveTailComposition
import MathlibExt.Algebra.Homology.DerivedTensor.ScalarPeriodicResolution
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Data.ZMod.Basic

/-!
# Nonflat periodic graded endomorphisms and coefficient actions

The supplied periodic projective resolution of R2 over R4 gives actual
signed-tail cohomology elements. The new graded ring equivalence carries
their nonzero square to native self-Ext. A product component is negative
in R4, before R2 identifies the signs. Positive source and target self-Ext
classes act nontrivially on a genuine biproduct coefficient module.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex HomComplex
open CategoryTheory.ProjectiveResolution CategoryTheory.Abelian
open ModuleCat.DerivedTensor

namespace MathlibExtTest.Ext.GradedEndPeriodicCoefficients

private abbrev R := ZMod 4
private abbrev C := ModuleCat.{0} R
private def reduction : R →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
private instance coefficientModule : Module R (ZMod 2) := Module.compHom (ZMod 2) reduction
private abbrev M : C := ModuleCat.of R (ZMod 2)
private abbrev U : C := ModuleCat.of R R
private abbrev V : C := M ⊞ M

private def augmentation : U ⟶ M := ModuleCat.ofHom
  { toFun := reduction
    map_add' := map_add reduction
    map_smul' a x := by
      change reduction (a * x) = reduction a * reduction x
      exact map_mul reduction a x }

private lemma augmentation_zero : scalarPeriodicMap (2 : R) ≫ augmentation = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change reduction (2 * x) = 0
  rw [map_mul, show reduction (2 : R) = 0 by decide, zero_mul]

private lemma scalar_exact : ∀ x : R, 2 * x = 0 → ∃ y : R, 2 * y = x := by decide

private def P : ProjectiveResolution M := scalarPeriodicResolution (2 : R)
  (by decide : (2 : R) * 2 = 0) augmentation augmentation_zero
  (ZMod.castHom_surjective (by decide : 2 ∣ 4))
  (by decide : ∀ x : R, augmentation.hom x = 0 → ∃ y : R, 2 * y = x) scalar_exact

private lemma P_d (n : ℕ) : P.complex.d (n + 1) n = scalarPeriodicMap (2 : R) :=
  scalarPeriodicComplex_d (2 : R) (by decide : (2 : R) * 2 = 0) n

private lemma P_π_zero : P.π.f 0 = augmentation :=
  scalarPeriodicAugmentation_f_zero (2 : R) (by decide : (2 : R) * 2 = 0)
    augmentation augmentation_zero

private lemma coefficient_two_zero (x : M) : (2 : R) • x = 0 := by
  change reduction (2 : R) * x = 0
  rw [show reduction (2 : R) = 0 by decide, zero_mul]

private lemma coefficient_not_flat : ¬ Module.Flat R M :=
  not_flat_of_scalar_periodic (2 : R) scalar_exact M coefficient_two_zero

private lemma coefficient_closed (n : ℕ) : P.complex.d (n + 1) n ≫ augmentation = 0 := by
  rw [P_d]
  exact augmentation_zero

private def alpha (n : ℕ) : Ext M M n := P.extMk augmentation (n + 1) rfl (coefficient_closed n)

private lemma alpha_positive_ne_zero (n : ℕ) : alpha (n + 1) ≠ 0 := by
  intro h
  obtain ⟨g, hg⟩ := (P.extMk_eq_zero_iff augmentation (n + 2) rfl
    (coefficient_closed (n + 1)) n rfl).mp h
  have hx := ConcreteCategory.congr_hom hg (1 : R)
  simp only [ModuleCat.comp_apply, P_d, scalarPeriodicMap_apply, mul_one] at hx
  have hzero : g.hom (2 : R) = 0 := by
    calc
      g.hom (2 : R) = g.hom ((2 : R) • (1 : R)) := by rw [smul_eq_mul, mul_one]
      _ = (2 : R) • g.hom (1 : R) := g.hom.map_smul _ _
      _ = 0 := coefficient_two_zero _
  have hone : augmentation.hom (1 : R) = (1 : M) := map_one reduction
  rw [hone, hzero] at hx
  exact (by decide : (0 : ZMod 2) ≠ 1) hx

private def ordinaryTail (a : ℕ) : P.UnsignedTail P a where
  map _ := 𝟙 U
  comm n := by rw [Category.id_comp, Category.comp_id, P_d n, P_d (a + n)]

private lemma alpha_square : (alpha 1).comp (alpha 1) rfl = alpha 2 := by
  have hs := (ordinaryTail 1).extMk_comp_one_one augmentation (coefficient_closed 1)
  have hv : (alpha 1).comp (alpha 1) rfl = -(alpha 2) := by
    simpa only [ordinaryTail, Category.id_comp, P_π_zero, alpha] using hs
  have ha : -augmentation = augmentation := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change -(reduction x) = reduction x
    exact (by decide : ∀ y : ZMod 2, -y = y) (reduction x)
  have hneg : -(alpha 2) = alpha 2 := by
    rw [alpha, P.neg_extMk, ha]
  exact hv.trans hneg

private def eta (n : ℕ) : CohomologyClass.PositiveEnd P.cochainComplex :=
  CohomologyClass.«include» Int.ofNatHom.toAddMonoidHom
    (CohomologyClass.mk (ordinaryTail n).signed.toCocycle)

private lemma eta_native (n : ℕ) : P.gradedEndEquiv (eta n) = Ext.«include» (alpha n) := by
  rw [eta, gradedEndEquiv_include, gradedClassEquiv_apply, CohomologyClass.postcomp_mk]
  change Ext.«include» (P.fromCocycle ((ordinaryTail n).signed.toCocycle.postcomp P.π')) = _
  rw [SignedTail.fromCocycle_postcomp_π', UnsignedTail.signed_map_zero,
    Category.id_comp, P_π_zero]
  rfl

private lemma eta_square : eta 1 * eta 1 = eta 2 := by
  apply P.gradedEndEquiv.injective
  rw [map_mul, eta_native, eta_native, eta_native, Ext.include_mul_include, alpha_square]

private lemma eta_square_ne_zero : eta 1 * eta 1 ≠ 0 := by
  intro h
  have hn := congrArg P.gradedEndEquiv h
  rw [eta_square, eta_native, map_zero, Ext.include_eq_zero_iff] at hn
  exact alpha_positive_ne_zero 1 hn

private def productComponent : U ⟶ U :=
  (P.cochainComplexXIso (-2) 2 rfl).inv ≫
    ((ordinaryTail 1).signed.toCocycle.comp (ordinaryTail 1).signed.toCocycle rfl).val.v
      (-2) 0 rfl ≫ (P.cochainComplexXIso 0 0 rfl).hom

private lemma productComponent_negative : productComponent = -(𝟙 U) := by
  rw [productComponent, Cochain.comp_v _ _ rfl (-2) (-1) 0 rfl rfl,
    SignedTail.toCocycle_v, SignedTail.toCocycle_v,
    UnsignedTail.signed_one_map_one, UnsignedTail.signed_map_zero]
  simp only [ordinaryTail, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.id_comp, Category.comp_id]

private lemma productComponent_nonidentity : productComponent ≠ 𝟙 U := by
  intro h
  rw [productComponent_negative] at h
  have hv := ConcreteCategory.congr_hom h (1 : R)
  change (-1 : R) = 1 at hv
  exact (by decide : (-1 : R) ≠ 1) hv

private def beta (n : ℕ) : Ext.Total M V := Ext.totalPostcomp biprod.inl (Ext.«include» (alpha n))

private lemma beta_detector (n : ℕ) : Ext.totalPostcomp biprod.fst (beta n) =
    Ext.«include» (alpha n) := by
  rw [beta, Ext.totalPostcomp_comp, biprod.inl_fst, Ext.totalPostcomp_id]

private lemma beta_two_ne_zero : beta 2 ≠ 0 := by
  intro h
  have hz := beta_detector 2
  rw [h, map_zero] at hz
  exact alpha_positive_ne_zero 1 ((Ext.include_eq_zero_iff (alpha 2)).mp hz.symm)

private lemma source_positive_action :
    Ext.sourceAction M V (MulOpposite.op (Ext.«include» (alpha 1))) (beta 1) = beta 2 := by
  rw [Ext.sourceAction_apply, beta, ← Ext.totalComp_postcomp,
    Ext.totalComp_include, alpha_square]
  rfl

private def rho : Ext V V 1 := (Ext.mk₀ biprod.fst).comp
  ((alpha 1).comp (Ext.mk₀ biprod.inl) (add_zero 1)) (zero_add 1)

private lemma target_positive_action :
    Ext.targetAction M V (Ext.«include» rho) (beta 1) = beta 2 := by
  rw [beta, Ext.totalPostcomp_include, Ext.targetAction_include]
  have hi : (Ext.mk₀ biprod.inl).comp rho (zero_add 1) =
      (alpha 1).comp (Ext.mk₀ biprod.inl) (add_zero 1) := by
    rw [rho, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
      biprod.inl_fst, Ext.mk₀_id_comp]
  rw [Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 1) (by omega), hi,
    ← Ext.comp_assoc_of_third_deg_zero, alpha_square]
  exact (Ext.totalPostcomp_include biprod.inl (alpha 2)).symm

private lemma rho_nonzero : rho ≠ 0 := by
  intro h
  have hx := target_positive_action
  rw [h, map_zero, map_zero, AddMonoidHom.zero_apply] at hx
  exact beta_two_ne_zero hx.symm

example : ¬ Module.Flat R M := coefficient_not_flat

example : P.gradedEndEquiv (eta 1 * eta 1) = Ext.«include» (alpha 2) := by
  rw [eta_square, eta_native]

example : eta 1 * eta 1 = eta 2 ∧ eta 1 * eta 1 ≠ 0 := ⟨eta_square, eta_square_ne_zero⟩

example : productComponent.hom (1 : R) = -1 ∧ productComponent ≠ 𝟙 U := by
  constructor
  · rw [productComponent_negative]; rfl
  · exact productComponent_nonidentity

example : Ext.sourceAction M V (MulOpposite.op (Ext.«include» (alpha 1))) (beta 1) = beta 2 ∧
    Ext.sourceAction M V (MulOpposite.op (Ext.«include» (alpha 1))) (beta 1) ≠ 0 := by
  constructor
  · exact source_positive_action
  · rw [source_positive_action]
    exact beta_two_ne_zero

example : rho ≠ 0 ∧ Ext.targetAction M V (Ext.«include» rho) (beta 1) = beta 2 :=
  ⟨rho_nonzero, target_positive_action⟩

example : Ext.totalPostcomp biprod.fst (beta 2) = Ext.«include» (alpha 2) ∧ beta 2 ≠ 0 :=
  ⟨beta_detector 2, beta_two_ne_zero⟩

example : letI := Ext.sourceModule M V
    MulOpposite.op (Ext.«include» (alpha 1)) • beta 1 = beta 2 := source_positive_action

end MathlibExtTest.Ext.GradedEndPeriodicCoefficients
