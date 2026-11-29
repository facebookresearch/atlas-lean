/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Category.CommAlgCat.PolynomialRelativePrism
import MathlibExt.Algebra.Category.CommAlgCat.CanonicalPolynomialSplitting
import MathlibExt.Algebra.Category.CommAlgCat.PolynomialCotangentPrism
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
public meta import Lean.Elab.Tactic.Omega

/-!+# Degree-two extension and the global polynomial relative homotopy

Over ZMod 6, the identity and augmentation-section maps on a free polynomial
resolution have an earned relative prism. An actual prefix through degree one
extends to degree two while preserving its earlier prescriptions. The three
new operators satisfy both endpoint, early, late and consecutive-middle face
equations on a proved nondegenerate outer generator. Its unequal adjacent face
pairs exclude both elementary degeneracies. The alternating differential detects 4,
while the actual chain-homotopy boundary correction detects -4 and is nonzero.
The variable and algebra carriers live in Type 1.
-/

noncomputable section

open CategoryTheory Opposite AlgebraicTopology CommAlgCat
open CommAlgCat.PolynomialPrismDegreeAssembly
open CommAlgCat.PolynomialRelativePrism
open scoped Simplicial

namespace HigherPolynomialRelativePrismTests

private abbrev k := ZMod 6
private abbrev Variables := ULift.{1} (Fin 1)
private abbrev A : CommAlgCat.{1} k := (free.{0, 1} k).obj Variables
private abbrev Q := polynomialResolution.{0, 1} k A
private abbrev P : Over ((SimplicialObject.const (CommAlgCat.{1} k)).obj A) := Over.mk Q.hom
private abbrev s := canonicalPolynomialSplitting.{0, 1} k A
private abbrev R := polynomialResolutionRightExtraOfPresentation.{0, 1}
  k Variables A (Iso.refl A)
private abbrev f : P ⟶ P := 𝟙 P
private def g : P ⟶ P := Over.homMk (Q.hom ≫ R.section_) (by
  change (Q.hom ≫ R.section_) ≫ Q.hom = Q.hom
  rw [Category.assoc, R.section_comp_augmentation, Category.comp_id])
private abbrev forgetModules : CommAlgCat.{1} k ⥤ ModuleCat.{1} k :=
  forget₂ (CommAlgCat.{1} k) (AlgCat.{1} k) ⋙
    forget₂ (AlgCat.{1} k) (ModuleCat.{1} k)
private theorem hQ : additiveResolutionCondition.{0, 1} k A P := by
  let M := additiveAugmentedResolution.{0, 1} k A P
  let ed := R.map forgetModules
  let _ : QuasiIso (AlternatingFaceMapComplex.ε.app M) := ed.quasiIso_augmentation
  let _ : QuasiIso (inclusionOfMooreComplexMap M.left) :=
    (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
      (Y := M.left)).quasiIso_hom
  change QuasiIso (inclusionOfMooreComplexMap M.left ≫ AlternatingFaceMapComplex.ε.app M)
  infer_instance

private abbrev b₁ := initial s f g hQ
private abbrev b₂ := extend s f g 0 b₁ hQ
private abbrev H := algebraHomotopy s f g hQ
private abbrev p₀ (a : A) := polynomialResolutionGenerator.{0, 1} k A 0 a
private abbrev q₁ : Q.left.obj (op ⦋1⦌) :=
  polynomialResolutionGenerator.{0, 1} k A 1 (2 : Q.left.obj (op ⦋0⦌))
private abbrev q₂ : Q.left.obj (op ⦋2⦌) :=
  polynomialResolutionGenerator.{0, 1} k A 2 (q₁ + 2)
private abbrev t (i : Fin 3) := (H.h i).hom q₂
private def freeZero : Q.left.obj (op ⦋0⦌) →ₐ[k] k :=
  (MvPolynomial.aeval (fun _ : A => 0)).comp
    (polynomialResolutionObjIso.{0, 1} k A 0).hom.hom
private def evaluation : A →ₐ[k] k := MvPolynomial.aeval (fun _ => 1)
private def detector : Q.left.obj (op ⦋2⦌) →ₐ[k] k :=
  (freeZero.comp (Q.left.δ (1 : Fin 2)).hom).comp (Q.left.δ (2 : Fin 3)).hom
private theorem freeZero_point (a : A) : freeZero (p₀ a) = 0 := by
  change (MvPolynomial.aeval (fun _ : A => (0 : k)))
    ((polynomialResolutionObjIso.{0, 1} k A 0).hom.hom (p₀ a)) = _
  rw [polynomialResolutionObjIso_hom_generator]
  exact MvPolynomial.aeval_X _ _
private theorem one_last (a : Q.left.obj (op ⦋0⦌)) :
    (Q.left.δ (1 : Fin 2)).hom (polynomialResolutionGenerator.{0, 1} k A 1 a) =
      p₀ ((Q.hom.app (op ⦋0⦌)).hom a) :=
  polynomialResolution_face_succ_generator.{0, 1} k A (0 : Fin 1) a
private theorem q₁_zero : (Q.left.δ (0 : Fin 2)).hom q₁ =
    (2 : Q.left.obj (op ⦋0⦌)) :=
  polynomialResolution_face_zero_generator.{0, 1} k A 0 _
private theorem q₁_last : (Q.left.δ (1 : Fin 2)).hom q₁ = p₀ (2 : A) :=
  (one_last 2).trans (congrArg p₀ (map_ofNat (Q.hom.app (op ⦋0⦌)).hom 2))
private theorem q₁_augmentation : (Q.hom.app (op ⦋1⦌)).hom q₁ = (2 : A) :=
  (polynomialResolution_augmentation_succ_generator.{0, 1} k A 0 _).trans
    (map_ofNat (Q.hom.app (op ⦋0⦌)).hom 2)
private theorem q₂_zero : (Q.left.δ (0 : Fin 3)).hom q₂ = q₁ + 2 :=
  polynomialResolution_face_zero_generator.{0, 1} k A 1 _
private theorem q₂_one : (Q.left.δ (1 : Fin 3)).hom q₂ =
    polynomialResolutionGenerator.{0, 1} k A 1 (4 : Q.left.obj (op ⦋0⦌)) := by
  have h := polynomialResolution_face_succ_generator.{0, 1} k A (0 : Fin 2) (q₁ + 2)
  rw [← polynomialResolution_map_δ.{0, 1} k A (0 : Fin 2)] at h
  change (Q.left.δ (1 : Fin 3)).hom q₂ =
    polynomialResolutionGenerator.{0, 1} k A 1 ((Q.left.δ (0 : Fin 2)).hom (q₁ + 2)) at h
  rw [map_add, q₁_zero, map_ofNat] at h
  exact h.trans (congrArg (polynomialResolutionGenerator.{0, 1} k A 1) (by norm_num))
private theorem q₂_last : (Q.left.δ (2 : Fin 3)).hom q₂ =
    polynomialResolutionGenerator.{0, 1} k A 1 (p₀ (2 : A) + 2) := by
  have h := polynomialResolution_face_succ_generator.{0, 1} k A (1 : Fin 2) (q₁ + 2)
  rw [← polynomialResolution_map_δ.{0, 1} k A (1 : Fin 2)] at h
  change (Q.left.δ (2 : Fin 3)).hom q₂ =
    polynomialResolutionGenerator.{0, 1} k A 1 ((Q.left.δ (1 : Fin 2)).hom (q₁ + 2)) at h
  rw [map_add, q₁_last, map_ofNat] at h
  exact h
private theorem q₂_augmentation : (Q.hom.app (op ⦋2⦌)).hom q₂ = (4 : A) := by
  have h := polynomialResolution_augmentation_succ_generator.{0, 1} k A 1 (q₁ + 2)
  rw [map_add, q₁_augmentation, map_ofNat] at h
  exact h.trans (by norm_num)
private theorem g_input : (g.left.app (op ⦋2⦌)).hom q₂ =
    (4 : Q.left.obj (op ⦋2⦌)) := by
  change (R.section_.app (op ⦋2⦌)).hom ((Q.hom.app (op ⦋2⦌)).hom q₂) = _
  exact (congrArg (R.section_.app (op ⦋2⦌)).hom q₂_augmentation).trans
    (map_ofNat (R.section_.app (op ⦋2⦌)).hom 4)
private theorem detector_input : detector q₂ = 0 := by
  change freeZero ((Q.left.δ (1 : Fin 2)).hom ((Q.left.δ (2 : Fin 3)).hom q₂)) = 0
  rw [q₂_last, one_last, freeZero_point]
private theorem face_zero_one_ne : (Q.left.δ (0 : Fin 3)).hom q₂ ≠
    (Q.left.δ (1 : Fin 3)).hom q₂ := by
  intro h
  rw [q₂_zero, q₂_one] at h
  have hc := congrArg
    (fun z => MvPolynomial.constantCoeff ((polynomialResolutionObjIso.{0, 1} k A 1).hom.hom z)) h
  rw [map_add, polynomialResolutionObjIso_hom_generator,
    polynomialResolutionObjIso_hom_generator, map_ofNat, map_add,
    MvPolynomial.constantCoeff_X, map_ofNat] at hc
  norm_num at hc
private theorem face_one_two_ne : (Q.left.δ (1 : Fin 3)).hom q₂ ≠
    (Q.left.δ (2 : Fin 3)).hom q₂ := by
  intro h
  rw [q₂_one, q₂_last] at h
  have hi : (4 : Q.left.obj (op ⦋0⦌)) = p₀ (2 : A) + 2 :=
    CanonicalPolynomialGeneratorPoints.point_injective k A 1 h
  have hc := congrArg
    (fun z => MvPolynomial.constantCoeff ((polynomialResolutionObjIso.{0, 1} k A 0).hom.hom z)) hi
  rw [map_ofNat, map_add, polynomialResolutionObjIso_hom_generator, map_ofNat,
    map_add, MvPolynomial.constantCoeff_X, map_ofNat, map_ofNat] at hc
  norm_num at hc
private theorem q₂_nonDegenerate :
    q₂ ∈ (CanonicalPolynomialGeneratorPoints.underlying.{0, 1} k A).nonDegenerate 2 := by
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate]
  intro h
  obtain ⟨m, hm, e, _, y, hy⟩ := (SSet.mem_degenerate_iff q₂).mp h
  have hnot : ¬ Function.Injective e.toOrderHom := by
    intro hi
    let _ : Mono e := SimplexCategory.mono_iff_injective.mpr hi
    have hle := SimplexCategory.len_le_of_mono e
    change 2 ≤ m at hle
    omega
  obtain ⟨i, e', he⟩ := SimplexCategory.eq_σ_comp_of_not_injective e hnot
  change (Q.left.map e.op).hom y = q₂ at hy
  rw [he, op_comp, Q.left.map_comp] at hy
  let z := (Q.left.map e'.op).hom y
  change (Q.left.σ i).hom z = q₂ at hy
  have hd := congrArg (fun a => a.hom z)
    ((Q.left.δ_comp_σ_self (i := i)).trans ((Q.left.δ_comp_σ_succ (i := i)).symm))
  change (Q.left.δ i.castSucc).hom ((Q.left.σ i).hom z) =
    (Q.left.δ i.succ).hom ((Q.left.σ i).hom z) at hd
  have hpair := (congrArg (Q.left.δ i.castSucc).hom hy).symm.trans
    (hd.trans (congrArg (Q.left.δ i.succ).hom hy))
  fin_cases i
  · exact face_zero_one_ne hpair
  · exact face_one_two_ne hpair
private theorem first_endpoint : (Q.left.δ (0 : Fin 4)).hom (t 0) =
    (4 : Q.left.obj (op ⦋2⦌)) := by
  have h := congrArg (fun a => a.hom q₂) (H.h_zero_comp_δ_zero 2)
  change (Q.left.δ (0 : Fin 4)).hom (t 0) = (g.left.app (op ⦋2⦌)).hom q₂ at h
  exact h.trans g_input
private theorem last_endpoint : (Q.left.δ (3 : Fin 4)).hom (t 2) = q₂ := by
  have h := congrArg (fun a => a.hom q₂) (H.h_last_comp_δ_last 2)
  change (Q.left.δ (3 : Fin 4)).hom (t 2) = q₂ at h
  exact h
private theorem prism_augmentation (i : Fin 3) :
    (Q.hom.app (op ⦋3⦌)).hom (t i) = (4 : A) := by
  have h := congrArg (fun a => a.hom q₂) (algebraOperator_augmentation s f g hQ i)
  change (Q.hom.app (op ⦋3⦌)).hom (t i) = (Q.hom.app (op ⦋2⦌)).hom q₂ at h
  exact h.trans q₂_augmentation

private abbrev modules := ((whiskeringObj _ _ _).obj forgetModules).obj Q.left
private abbrev C := AlternatingFaceMapComplex.obj modules
private abbrev moduleHomotopy := (H.whiskerRight forgetModules).toChainHomotopy
private abbrev correction : C.X 2 ⟶ C.X 2 :=
  dNext 2 moduleHomotopy.hom + prevD 2 moduleHomotopy.hom
private theorem differential_two_detected :
    evaluation ((Q.hom.app (op ⦋1⦌)).hom ((C.d 2 1).hom q₂)) = (4 : k) := by
  have hd : C.d 2 1 = modules.δ (0 : Fin 3) - modules.δ (1 : Fin 3) +
      modules.δ (2 : Fin 3) := by
    rw [AlternatingFaceMapComplex.obj_d_eq modules 1]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      pow_zero, pow_one, pow_two, neg_mul_neg, one_mul, one_smul, neg_one_zsmul,
      add_zero, sub_eq_add_neg, add_assoc]
  have hε (i : Fin 3) : (Q.hom.app (op ⦋1⦌)).hom ((Q.left.δ i).hom q₂) = (4 : A) := by
    have h := congrArg (fun a => a.hom q₂)
      ((Q.hom.naturality (SimplexCategory.δ i).op).trans (Category.comp_id _))
    change (Q.hom.app (op ⦋1⦌)).hom ((Q.left.δ i).hom q₂) =
      (Q.hom.app (op ⦋2⦌)).hom q₂ at h
    exact h.trans q₂_augmentation
  rw [hd]
  change evaluation ((Q.hom.app (op ⦋1⦌)).hom
    ((Q.left.δ (0 : Fin 3)).hom q₂ - (Q.left.δ (1 : Fin 3)).hom q₂ +
      (Q.left.δ (2 : Fin 3)).hom q₂)) = _
  rw [map_add, map_sub, hε, hε, hε, sub_self, zero_add, map_ofNat]
private theorem correction_detected : detector (correction.hom q₂) = (-4 : k) := by
  have hc := (eq_sub_iff_add_eq).mpr (moduleHomotopy.comm 2).symm
  have h := congrArg (fun a => a.hom q₂) hc
  change correction.hom q₂ = q₂ - (g.left.app (op ⦋2⦌)).hom q₂ at h
  rw [h, map_sub, detector_input, g_input, map_ofNat, zero_sub]

example : q₂ ∈ (CanonicalPolynomialGeneratorPoints.underlying.{0, 1} k A).nonDegenerate 2 :=
  q₂_nonDegenerate
example : b₂.prescribed 1 = b₁.prescribed 1 :=
  extend_prescribed_old s f g 0 b₁ hQ 1 (by decide)
example : algebraOperator s f g hQ (0 : Fin 2) =
    PolynomialPrismDegreeOne.first s f g hQ := by
  have h := operator_agrees s f g hQ 0 1 (by decide) 0 (by decide)
  change algebraOperator s f g hQ (0 : Fin 2) =
    s.splitting.prismDegree (initialPrescriptions s f g hQ) (0 : Fin 2) at h
  exact h.trans (initial_first s f g hQ)
example : (Q.left.δ (0 : Fin 4)).hom (t 0) =
    (4 : Q.left.obj (op ⦋2⦌)) := first_endpoint
example : (Q.left.δ (3 : Fin 4)).hom (t 2) = q₂ := last_endpoint
example : (Q.left.δ (0 : Fin 4)).hom (t 1) = (H.h (0 : Fin 2)).hom q₁ + 2 := by
  have h := congrArg (fun a => a.hom q₂)
    (H.h_succ_comp_δ_castSucc_of_lt (0 : Fin 3) (0 : Fin 2) (by decide))
  change (Q.left.δ (0 : Fin 4)).hom (t 1) =
    (H.h (0 : Fin 2)).hom ((Q.left.δ (0 : Fin 3)).hom q₂) at h
  rw [q₂_zero, map_add, map_ofNat] at h
  exact h
example : (Q.left.δ (3 : Fin 4)).hom (t 1) = (H.h (1 : Fin 2)).hom
    (polynomialResolutionGenerator.{0, 1} k A 1 (p₀ (2 : A) + 2)) := by
  have h := congrArg (fun a => a.hom q₂)
    (H.h_castSucc_comp_δ_succ_of_lt (2 : Fin 3) (1 : Fin 2) (by decide))
  change (Q.left.δ (3 : Fin 4)).hom (t 1) =
    (H.h (1 : Fin 2)).hom ((Q.left.δ (2 : Fin 3)).hom q₂) at h
  exact h.trans (congrArg (H.h (1 : Fin 2)).hom q₂_last)
example : (Q.left.δ (1 : Fin 4)).hom (t 1) =
    (Q.left.δ (1 : Fin 4)).hom (t 0) := by
  have h := congrArg (fun a => a.hom q₂)
    (H.h_succ_comp_δ_castSucc_succ (0 : Fin 2))
  exact h
example : (Q.left.δ (2 : Fin 4)).hom (t 2) =
    (Q.left.δ (2 : Fin 4)).hom (t 1) := by
  have h := congrArg (fun a => a.hom q₂)
    (H.h_succ_comp_δ_castSucc_succ (1 : Fin 2))
  exact h
example : ∀ i : Fin 3, evaluation ((Q.hom.app (op ⦋3⦌)).hom (t i)) = (4 : k) := by
  intro i
  exact (congrArg evaluation (prism_augmentation i)).trans (map_ofNat evaluation 4)
example : t (1 : Fin 3) ≠ 0 := by
  intro h
  have hv := congrArg (fun z => evaluation ((Q.hom.app (op ⦋3⦌)).hom z)) h
  rw [prism_augmentation, map_ofNat, map_zero, map_zero] at hv
  norm_num at hv
example : evaluation ((Q.hom.app (op ⦋1⦌)).hom ((C.d 2 1).hom q₂)) = (4 : k) :=
  differential_two_detected
example : (C.d 2 1).hom q₂ ≠ 0 := by
  intro h
  have hv := congrArg (fun z => evaluation ((Q.hom.app (op ⦋1⦌)).hom z)) h
  rw [differential_two_detected, map_zero, map_zero] at hv
  norm_num at hv
example : detector (correction.hom q₂) = (-4 : k) := correction_detected
example : correction.hom q₂ ≠ 0 := by
  intro h
  have hv := congrArg detector h
  rw [correction_detected, map_zero] at hv
  norm_num at hv

end HigherPolynomialRelativePrismTests

end
