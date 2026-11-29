/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Category.CommAlgCat.PolynomialPrismDegreeOne
import MathlibExt.Algebra.Category.CommAlgCat.CanonicalPolynomialSplitting
import MathlibExt.Algebra.Category.CommAlgCat.PolynomialCotangentPrism
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Tactic.Omega

/-!
# Glued degree-one polynomial prisms over ZMod 6

The identity and augmentation-section endomorphisms of the free polynomial
resolution act differently on the nondegenerate generator indexed by the constant 2.
The whole-source degree-one prism maps have endpoint faces 2 and that generator,
a common middle edge with boundary detected as 2, and the two prescribed
source-degeneracy routes. The second triangle's actual alternating differential
also has detected value 2 and is nonzero. The variables and algebra carriers live
in Type 1; the additive resolution condition comes from the actual extra degeneracy.
-/

noncomputable section

open CategoryTheory Opposite AlgebraicTopology CommAlgCat
open CommAlgCat.PolynomialPrismFirstNondegenerateTriangle
open scoped Simplicial

namespace DegreeOnePolynomialPrismTests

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

private abbrev p₀ (a : A) := polynomialResolutionGenerator.{0, 1} k A 0 a
private abbrev q : Q.left.obj (op ⦋1⦌) :=
  polynomialResolutionGenerator.{0, 1} k A 1 (2 : Q.left.obj (op ⦋0⦌))
private abbrev U := CanonicalPolynomialGeneratorPoints.underlying.{0, 1} k A
private theorem q_nonDegenerate : q ∈ U.nonDegenerate 1 := by
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate]
  intro h
  obtain ⟨m, hm, e, he, y, hy⟩ := (SSet.mem_degenerate_iff q).mp h
  have hm0 : m = 0 := by omega
  subst m
  have he0 : e = SimplexCategory.σ (0 : Fin 1) :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  subst e
  have hgen : CanonicalPolynomialGeneratorPoints.IsGenerator k A 1
      ((Q.left.σ (0 : Fin 1)).hom y) := ⟨2, hy⟩
  obtain ⟨a, ha⟩ := CanonicalPolynomialGeneratorPoints.degeneracy_preimage_generator
    k A (0 : Fin 1) y hgen
  have hindex : p₀ a = (2 : Q.left.obj (op ⦋0⦌)) := by
    apply CanonicalPolynomialGeneratorPoints.point_injective k A 1
    exact (polynomialResolution_degeneracy_zero_generator.{0, 1} k A 0 a).symm.trans
      ((congrArg (Q.left.σ (0 : Fin 1)).hom ha).symm.trans hy)
  have hc := congrArg
    (fun z => MvPolynomial.constantCoeff ((polynomialResolutionObjIso.{0, 1} k A 0).hom.hom z))
    hindex
  rw [polynomialResolutionObjIso_hom_generator, MvPolynomial.constantCoeff_X,
    map_ofNat, map_ofNat] at hc
  norm_num at hc

private abbrev H₀ := PolynomialPrismDegreeOne.first s f g hQ
private abbrev H₁ := PolynomialPrismDegreeOne.second s f g hQ
private abbrev t₀ : Q.left.obj (op ⦋2⦌) := H₀.hom q
private abbrev t₁ : Q.left.obj (op ⦋2⦌) := H₁.hom q
private def freeZero : Q.left.obj (op ⦋0⦌) →ₐ[k] k :=
  (MvPolynomial.aeval (fun _ : A => 0)).comp
    (polynomialResolutionObjIso.{0, 1} k A 0).hom.hom
private def evaluation : A →ₐ[k] k := MvPolynomial.aeval (fun _ => 1)
private def edgeDetector : Q.left.obj (op ⦋1⦌) →ₐ[k] k :=
  freeZero.comp (Q.left.δ (1 : Fin 2)).hom
private theorem freeZero_point (a : A) : freeZero (p₀ a) = 0 := by
  change (MvPolynomial.aeval (fun _ : A => (0 : k)))
    ((polynomialResolutionObjIso.{0, 1} k A 0).hom.hom (p₀ a)) = _
  rw [polynomialResolutionObjIso_hom_generator]
  exact MvPolynomial.aeval_X _ _
private theorem q_augmentation : (Q.hom.app (op ⦋1⦌)).hom q = (2 : A) :=
  (polynomialResolution_augmentation_succ_generator.{0, 1}
    k A 0 (2 : Q.left.obj (op ⦋0⦌))).trans
      (map_ofNat (Q.hom.app (op ⦋0⦌)).hom 2)
private theorem g_input : (g.left.app (op ⦋1⦌)).hom q =
    (2 : Q.left.obj (op ⦋1⦌)) := by
  change (R.section_.app (op ⦋1⦌)).hom ((Q.hom.app (op ⦋1⦌)).hom q) = _
  exact (congrArg (R.section_.app (op ⦋1⦌)).hom q_augmentation).trans
    (map_ofNat (R.section_.app (op ⦋1⦌)).hom 2)
private theorem q_last_face : (Q.left.δ (1 : Fin 2)).hom q = p₀ (2 : A) := by
  have h := polynomialResolution_face_succ_generator.{0, 1} k A
    (0 : Fin 1) (2 : Q.left.obj (op ⦋0⦌))
  exact h.trans (congrArg p₀
    (map_ofNat (Comonad.cobarEpsilonAtPos (polynomialComonad.{0, 1} k) 0 0 A).hom 2))
private theorem q_zero_face : (Q.left.δ (0 : Fin 2)).hom q =
    (2 : Q.left.obj (op ⦋0⦌)) :=
  polynomialResolution_face_zero_generator.{0, 1} k A 0 _

private theorem first_zero : (Q.left.δ (0 : Fin 3)).hom t₀ =
    (2 : Q.left.obj (op ⦋1⦌)) := by
  have h := congrArg (fun a => a.hom q) (PolynomialPrismDegreeOne.first_zero_face s f g hQ)
  change (Q.left.δ (0 : Fin 3)).hom t₀ = (g.left.app (op ⦋1⦌)).hom q at h
  exact h.trans g_input
private theorem second_last : (Q.left.δ (2 : Fin 3)).hom t₁ = q := by
  have h := congrArg (fun a => a.hom q) (PolynomialPrismDegreeOne.second_last_face s f g hQ)
  change (Q.left.δ (2 : Fin 3)).hom t₁ = q at h
  exact h
private theorem second_zero : (Q.left.δ (0 : Fin 3)).hom t₁ =
    (2 : Q.left.obj (op ⦋1⦌)) := by
  have h := congrArg (fun a => a.hom q) (PolynomialPrismDegreeOne.second_zero_face s f g hQ)
  change (Q.left.δ (0 : Fin 3)).hom t₁ =
    (baseEdge s f g hQ).hom ((Q.left.δ (0 : Fin 2)).hom q) at h
  exact h.trans ((congrArg (baseEdge s f g hQ).hom q_zero_face).trans
    (map_ofNat (baseEdge s f g hQ).hom 2))
private theorem first_last_detected : edgeDetector ((Q.left.δ (2 : Fin 3)).hom t₀) = 0 := by
  have h := congrArg (fun a => a.hom q) (PolynomialPrismDegreeOne.first_last_face s f g hQ)
  change (Q.left.δ (2 : Fin 3)).hom t₀ =
    (baseEdge s f g hQ).hom ((Q.left.δ (1 : Fin 2)).hom q) at h
  have he := congrArg (fun a => a.hom (p₀ (2 : A))) (baseEdge_one_face s f g hQ)
  change (Q.left.δ (1 : Fin 2)).hom ((baseEdge s f g hQ).hom (p₀ (2 : A))) =
    p₀ (2 : A) at he
  exact (congrArg edgeDetector h).trans
    ((congrArg (fun z => edgeDetector ((baseEdge s f g hQ).hom z)) q_last_face).trans
      ((congrArg freeZero he).trans (freeZero_point 2)))
private theorem glued : (Q.left.δ (1 : Fin 3)).hom t₁ =
    (Q.left.δ (1 : Fin 3)).hom t₀ := by
  have h := congrArg (fun a => a.hom q) (PolynomialPrismDegreeOne.middle_gluing s f g hQ)
  change (Q.left.δ (1 : Fin 3)).hom t₁ = (Q.left.δ (1 : Fin 3)).hom t₀ at h
  exact h
private abbrev middle := (Q.left.δ (1 : Fin 3)).hom t₀
private theorem middle_zero : freeZero ((Q.left.δ (0 : Fin 2)).hom middle) = 2 := by
  have h := congrArg (fun a => a.hom t₀)
    (Q.left.δ_comp_δ_self (i := (0 : Fin 2)))
  change (Q.left.δ (0 : Fin 2)).hom ((Q.left.δ (0 : Fin 3)).hom t₀) =
    (Q.left.δ (0 : Fin 2)).hom middle at h
  exact (congrArg freeZero h).symm.trans
    ((congrArg (fun z => freeZero ((Q.left.δ (0 : Fin 2)).hom z)) first_zero).trans
      ((congrArg freeZero (map_ofNat (Q.left.δ (0 : Fin 2)).hom 2)).trans
        (map_ofNat freeZero 2)))
private theorem middle_last : edgeDetector middle = 0 := by
  have h := congrArg (fun a => a.hom t₀)
    (Q.left.δ_comp_δ_self (i := (1 : Fin 2)))
  change (Q.left.δ (1 : Fin 2)).hom middle =
    (Q.left.δ (1 : Fin 2)).hom ((Q.left.δ (2 : Fin 3)).hom t₀) at h
  exact (congrArg freeZero h).trans first_last_detected
private theorem second_augmentation : (Q.hom.app (op ⦋2⦌)).hom t₁ = (2 : A) := by
  have h := congrArg (fun a => a.hom q) (PolynomialPrismDegreeOne.second_augmentation s f g hQ)
  change (Q.hom.app (op ⦋2⦌)).hom t₁ = (Q.hom.app (op ⦋1⦌)).hom q at h
  exact h.trans q_augmentation

private abbrev x : A := MvPolynomial.X (ULift.up (0 : Fin 1))
private abbrev degenerateInput := (Q.left.σ (0 : Fin 1)).hom (p₀ x)
private theorem degenerate_augmentation :
    (Q.hom.app (op ⦋1⦌)).hom degenerateInput = x := by
  have h := congrArg (fun a => a.hom (p₀ x))
    ((Q.hom.naturality (SimplexCategory.σ (0 : Fin 1)).op).trans (Category.comp_id _))
  change (Q.hom.app (op ⦋1⦌)).hom degenerateInput =
    (Q.hom.app (op ⦋0⦌)).hom (p₀ x) at h
  exact h.trans (polynomialResolution_augmentation_zero_generator.{0, 1} k A x)

private abbrev modules :=
  ((whiskeringObj _ _ _).obj forgetModules).obj Q.left
private abbrev C := AlternatingFaceMapComplex.obj modules
private theorem differential_two (z : Q.left.obj (op ⦋2⦌)) :
    (C.d 2 1).hom z = (Q.left.δ (0 : Fin 3)).hom z -
      (Q.left.δ (1 : Fin 3)).hom z + (Q.left.δ (2 : Fin 3)).hom z := by
  have hd : C.d 2 1 = modules.δ (0 : Fin 3) - modules.δ (1 : Fin 3) +
      modules.δ (2 : Fin 3) := by
    rw [AlternatingFaceMapComplex.obj_d_eq modules 1]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      pow_zero, pow_one, pow_two, one_smul, neg_one_zsmul, add_zero,
      sub_eq_add_neg, add_assoc]
  rw [hd]
  rfl
private theorem second_differential_detected : edgeDetector ((C.d 2 1).hom t₁) = 2 := by
  rw [differential_two, map_add, map_sub, second_zero, second_last, glued, middle_last]
  change edgeDetector (2 : Q.left.obj (op ⦋1⦌)) - 0 + freeZero
    ((Q.left.δ (1 : Fin 2)).hom q) = _
  rw [map_ofNat, q_last_face, freeZero_point]
  simp only [sub_zero, add_zero]

example : q ∈ U.nonDegenerate 1 := q_nonDegenerate
example : (Q.left.δ (0 : Fin 3)).hom t₀ = (2 : Q.left.obj (op ⦋1⦌)) := first_zero
example : (Q.left.δ (0 : Fin 3)).hom t₁ = (2 : Q.left.obj (op ⦋1⦌)) := second_zero
example : (Q.left.δ (2 : Fin 3)).hom t₁ = q := second_last
example : (Q.left.δ (1 : Fin 3)).hom t₁ = (Q.left.δ (1 : Fin 3)).hom t₀ := glued
example : evaluation ((Q.hom.app (op ⦋2⦌)).hom t₁) = (2 : k) :=
  (congrArg evaluation second_augmentation).trans (map_ofNat evaluation 2)
example : freeZero ((Q.left.δ (0 : Fin 2)).hom middle -
    (Q.left.δ (1 : Fin 2)).hom middle) = (2 : k) := by
  rw [map_sub, middle_zero]
  change (2 : k) - edgeDetector middle = _
  rw [middle_last, sub_zero]
example : (Q.left.δ (0 : Fin 2)).hom middle -
    (Q.left.δ (1 : Fin 2)).hom middle ≠ 0 := by
  intro h
  have hv := congrArg freeZero h
  rw [map_sub, middle_zero, map_zero] at hv
  change (2 : k) - edgeDetector middle = 0 at hv
  rw [middle_last, sub_zero] at hv
  norm_num at hv
example : H₀.hom degenerateInput = (Q.left.σ (1 : Fin 2)).hom
    ((baseEdge s f g hQ).hom (p₀ x)) := by
  have h := congrArg (fun a => a.hom (p₀ x))
    (PolynomialPrismDegreeOne.first_degeneracy s f g hQ)
  change H₀.hom degenerateInput = (Q.left.σ (1 : Fin 2)).hom
    ((baseEdge s f g hQ).hom (p₀ x)) at h
  exact h
example : H₁.hom degenerateInput = (Q.left.σ (0 : Fin 2)).hom
    ((baseEdge s f g hQ).hom (p₀ x)) := by
  have h := congrArg (fun a => a.hom (p₀ x))
    (PolynomialPrismDegreeOne.second_degeneracy s f g hQ)
  change H₁.hom degenerateInput = (Q.left.σ (0 : Fin 2)).hom
    ((baseEdge s f g hQ).hom (p₀ x)) at h
  exact h
example : evaluation ((Q.hom.app (op ⦋2⦌)).hom (H₀.hom degenerateInput)) = (1 : k) := by
  have h := congrArg (fun a => a.hom degenerateInput)
    (PolynomialPrismDegreeOne.first_augmentation s f g hQ)
  change (Q.hom.app (op ⦋2⦌)).hom (H₀.hom degenerateInput) =
    (Q.hom.app (op ⦋1⦌)).hom degenerateInput at h
  exact (congrArg evaluation (h.trans degenerate_augmentation)).trans
    (MvPolynomial.aeval_X _ _)
example : edgeDetector ((C.d 2 1).hom t₁) = (2 : k) := second_differential_detected
example : (C.d 2 1).hom t₁ ≠ 0 := by
  intro h
  have hv := congrArg edgeDetector h
  rw [second_differential_detected, map_zero] at hv
  norm_num at hv

end DegreeOnePolynomialPrismTests

end
