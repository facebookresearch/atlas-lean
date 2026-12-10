/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Abelian.Ext.CylinderProjectiveComparison
import MathlibExt.CategoryTheory.Abelian.Ext.ComparisonNaturality
import MathlibExt.Algebra.Homology.DerivedTensor.ScalarPeriodicResolution
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Data.ZMod.Basic

/-!
# Positive nonflat Ext under actual cylinder comparison maps

The existing scalar-periodic resolution of R2 over R4 and its native
cylinder give actual distinct comparison maps. Positive native Ext
classes and their biproduct coefficient images stay nonzero under the
new cohomology transport. The actual graded End transport agrees with
the published native Ext model, and an actual coefficient swap changes
a detected nonzero lane. No target projectivity or comparison value is
supplied as an assumption.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex HomComplex
open CategoryTheory.ProjectiveResolution CategoryTheory.Abelian
open ModuleCat.DerivedTensor

namespace MathlibExtTest.Ext.PeriodicCylinderComparison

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

private abbrev Q := P.cylinderResolution
private abbrev a₀ := P.cylinderInclusion₀
private abbrev a₁ := P.cylinderInclusion₁
private abbrev p := P.cylinderProjection

private lemma P_d (n : ℕ) : P.complex.d (n + 1) n = scalarPeriodicMap (2 : R) :=
  scalarPeriodicComplex_d (2 : R) (by decide : (2 : R) * 2 = 0) n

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
  have hg₂ : g.hom (2 : R) = 0 := by
    calc
      g.hom (2 : R) = g.hom ((2 : R) • (1 : R)) := by rw [smul_eq_mul, mul_one]
      _ = (2 : R) • g.hom (1 : R) := g.hom.map_smul _ _
      _ = 0 := coefficient_two_zero _
  have hπ : augmentation.hom (1 : R) = (1 : M) := map_one reduction
  rw [hg₂, hπ] at hx
  exact (by decide : (0 : ZMod 2) ≠ 1) hx

private def x (n : ℕ) : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj M) (n : ℤ) :=
  P.extAddEquivCohomologyClass (alpha n)

private def y (n : ℕ) : CohomologyClass Q.cochainComplex ((singleFunctor C 0).obj M) (n : ℤ) :=
  CohomologyClass.sourceEquivOfQuasiIso a₀.hom' (n : ℤ) (x n)

private lemma x_native (n : ℕ) : P.fromCohomologyClass (x n) = alpha n :=
  P.extAddEquivCohomologyClass.symm_apply_apply _

private lemma y_native (n : ℕ) : Q.fromCohomologyClass (y n) = alpha n := by
  rw [y, fromCohomologyClass_source_quasiIso (Iso.refl M), Ext.mk₀_id_comp, x_native]

private lemma y_positive_ne_zero (n : ℕ) : y (n + 1) ≠ 0 := by
  intro h
  have hx := y_native (n + 1)
  rw [h] at hx
  simp only [fromCohomologyClass, extEquivCohomologyClass_symm_zero] at hx
  exact alpha_positive_ne_zero n hx.symm

private lemma two_comparisons_same (n : ℕ) : y n =
    CohomologyClass.sourceEquivOfQuasiIso a₁.hom' (n : ℤ) (x n) :=
  sourceQuasiIsoTransport_comparison_independent a₀ a₁ _

private lemma actual_projection (n : ℕ) : y n = (x n).precomp p.hom' := by
  rw [y, CohomologyClass.sourceEquivOfQuasiIso_apply,
    inverseClass_eq_reverse_comparison a₀ p]
  rfl

private lemma source_degree_zero_nonzero : (𝟙 (P.complex.X 0)) ≠ 0 := by
  intro h
  have hv := ConcreteCategory.congr_hom h (1 : R)
  change (1 : R) = 0 at hv
  exact (by decide : (1 : R) ≠ 0) hv

private lemma projection_not_iso : ¬ IsIso p.hom := by
  intro h
  letI := h
  exact P.cylinder_projection_not_mono source_degree_zero_nonzero inferInstance

private def rho : CohomologyClass.PositiveEnd P.cochainComplex :=
  P.gradedEndEquiv.symm (Ext.«include» (alpha 1))

private def rho' : CohomologyClass.PositiveEnd Q.cochainComplex :=
  CohomologyClass.gradedEndEquivOfQuasiIso Int.ofNatHom.toAddMonoidHom a₀.hom' rho

private lemma rho_native : P.gradedEndEquiv rho = Ext.«include» (alpha 1) :=
  P.gradedEndEquiv.apply_symm_apply _

private lemma rho'_native : Q.gradedEndEquiv rho' = Ext.«include» (alpha 1) := by
  rw [rho', P.cylinder_gradedEnd_transport, gradedEndModelChange_native, rho_native]

private lemma rho'_ne_zero : rho' ≠ 0 := by
  intro h
  have hx := rho'_native
  rw [h, map_zero] at hx
  exact alpha_positive_ne_zero 0 ((Ext.include_eq_zero_iff _).mp hx.symm)

private def first (n : ℕ) :
    CohomologyClass Q.cochainComplex ((singleFunctor C 0).obj V) (n : ℤ) :=
  CohomologyClass.sourceEquivOfQuasiIso a₀.hom' (n : ℤ)
    ((x n).postcomp ((singleFunctor C 0).map biprod.inl))

private def second (n : ℕ) :
    CohomologyClass Q.cochainComplex ((singleFunctor C 0).obj V) (n : ℤ) :=
  CohomologyClass.sourceEquivOfQuasiIso a₀.hom' (n : ℤ)
    ((x n).postcomp ((singleFunctor C 0).map biprod.inr))

private lemma first_detector (n : ℕ) :
    (first n).postcomp ((singleFunctor C 0).map biprod.fst) = y n := by
  rw [first, CohomologyClass.sourceEquivOfQuasiIso_postcomp,
    CohomologyClass.postcomp_postcomp, ← Functor.map_comp, biprod.inl_fst,
    Functor.map_id, CohomologyClass.postcomp_id]
  rfl

private lemma second_first_zero (n : ℕ) :
    (second n).postcomp ((singleFunctor C 0).map biprod.fst) = 0 := by
  rw [second, CohomologyClass.sourceEquivOfQuasiIso_postcomp,
    CohomologyClass.postcomp_postcomp, ← Functor.map_comp, biprod.inr_fst]
  rw [Functor.map_zero]
  have hz : Cocycle.ofHom (0 : (singleFunctor C 0).obj M ⟶ (singleFunctor C 0).obj V) = 0 := by
    apply Cocycle.ext
    exact Cochain.ofHom_zero _ _
  rw [CohomologyClass.postcomp, hz, CohomologyClass.mk_zero, CohomologyClass.comp_zero]

private lemma lanes_distinct : first 1 ≠ second 1 := by
  intro h
  have hd := congrArg (fun z => z.postcomp ((singleFunctor C 0).map biprod.fst)) h
  rw [first_detector, second_first_zero] at hd
  exact y_positive_ne_zero 0 hd

private def swap : V ≅ V where
  hom := biprod.lift biprod.snd biprod.fst
  inv := biprod.lift biprod.snd biprod.fst
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

private lemma swap_inl : (biprod.inl : M ⟶ V) ≫ swap.hom = biprod.inr := by
  ext <;> simp [swap]

private lemma transported_swap :
    CohomologyClass.coefficientEquivOfQuasiIso a₀.hom' ((singleFunctor C 0).map swap.hom) 1
      ((x 1).postcomp ((singleFunctor C 0).map biprod.inl)) = second 1 := by
  rw [CohomologyClass.coefficientEquivOfQuasiIso_apply,
    CohomologyClass.sourceEquivOfQuasiIso_postcomp, CohomologyClass.postcomp_postcomp,
    ← Functor.map_comp, swap_inl]
  rw [second, CohomologyClass.sourceEquivOfQuasiIso_postcomp]

example : ¬ Module.Flat R M ∧ alpha 1 ≠ 0 ∧ alpha 2 ≠ 0 :=
  ⟨coefficient_not_flat, alpha_positive_ne_zero 0, alpha_positive_ne_zero 1⟩

example : QuasiIso p.hom ∧ ¬ IsIso p.hom ∧ a₀.hom ≠ a₁.hom :=
  ⟨inferInstance, projection_not_iso, P.cylinder_inclusions_ne source_degree_zero_nonzero⟩

example : Q.fromCohomologyClass (y 1) = alpha 1 ∧ y 1 ≠ 0 :=
  ⟨y_native 1, y_positive_ne_zero 0⟩

example : y 2 = CohomologyClass.sourceEquivOfQuasiIso a₁.hom' 2 (x 2) ∧
    y 2 = (x 2).precomp p.hom' := ⟨two_comparisons_same 2, actual_projection 2⟩

example : Q.gradedEndEquiv rho' = Ext.«include» (alpha 1) ∧ rho' ≠ 0 :=
  ⟨rho'_native, rho'_ne_zero⟩

example : rho' = P.gradedEndModelChange Q rho := P.cylinder_gradedEnd_transport rho

example : (first 1).postcomp ((singleFunctor C 0).map biprod.fst) = y 1 ∧
    first 1 ≠ second 1 := ⟨first_detector 1, lanes_distinct⟩

example : CohomologyClass.coefficientEquivOfQuasiIso a₀.hom' ((singleFunctor C 0).map swap.hom) 1
      ((x 1).postcomp ((singleFunctor C 0).map biprod.inl)) = second 1 ∧
    CohomologyClass.coefficientEquivOfQuasiIso a₀.hom' ((singleFunctor C 0).map swap.hom) 1
      ((x 1).postcomp ((singleFunctor C 0).map biprod.inl)) ≠ first 1 := by
  constructor
  · exact transported_swap
  · rw [transported_swap]
    exact Ne.symm lanes_distinct

end MathlibExtTest.Ext.PeriodicCylinderComparison
