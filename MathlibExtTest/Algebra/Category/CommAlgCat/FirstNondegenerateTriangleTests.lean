/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Category.CommAlgCat.PolynomialPrismFirstNondegenerateTriangle
import MathlibExt.Algebra.Category.CommAlgCat.CanonicalPolynomialSplitting
import MathlibExt.Algebra.Category.CommAlgCat.PolynomialCotangentPrism
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Tactic.Omega

/-!
# A nondegenerate polynomial triangle in characteristic six

The constant index2 is not a degree-zero generator, so its outer polynomial
generator gives a genuine nondegenerate degree-one coordinate. The identity
and actual augmentation-section endomorphisms determine a two-simplex with
prescribed exterior faces. Their detected values are2 and0, its augmentation
is2, and the middle edge has a nonzero boundary detected as2.
The polynomial algebra carrier and variable index live in Type1.
-/

noncomputable section

open CategoryTheory Opposite AlgebraicTopology CommAlgCat
open CommAlgCat.PolynomialPrismFirstNondegenerateTriangle
open scoped Simplicial

namespace FirstNondegenerateTriangleTests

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
private abbrev γ : CanonicalPolynomialGeneratorPoints.Variables.{0, 1} k A 1 :=
  ⟨2, q_nonDegenerate⟩
private abbrev input : (free.{0, 1} k).obj (s.variables 1) := MvPolynomial.X γ
private abbrev t : Q.left.obj (op ⦋2⦌) := (triangle s f g hQ).hom input
private def freeZero : Q.left.obj (op ⦋0⦌) →ₐ[k] k :=
  (MvPolynomial.aeval (fun _ : A => 0)).comp
    (polynomialResolutionObjIso.{0, 1} k A 0).hom.hom
private def evaluation : A →ₐ[k] k := MvPolynomial.aeval (fun _ => 1)
private def edgeDetector (z : Q.left.obj (op ⦋1⦌)) : k :=
  freeZero ((Q.left.δ (1 : Fin 2)).hom z)
private theorem freeZero_point (a : A) : freeZero (p₀ a) = 0 := by
  change (MvPolynomial.aeval (fun _ : A => (0 : k)))
    ((polynomialResolutionObjIso.{0, 1} k A 0).hom.hom (p₀ a)) = _
  rw [polynomialResolutionObjIso_hom_generator]
  exact MvPolynomial.aeval_X _ _
private theorem coordinate_input : (coordinate s).hom input = q :=
  canonicalPolynomialSplitting_ι_X.{0, 1} k A 1 γ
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

private theorem t_zero : (Q.left.δ (0 : Fin 3)).hom t =
    (2 : Q.left.obj (op ⦋1⦌)) := by
  have h := congrArg (fun a => a.hom input) (triangle_zero_face s f g hQ)
  change (Q.left.δ (0 : Fin 3)).hom t = (g.left.app (op ⦋1⦌)).hom
    ((coordinate s).hom input) at h
  exact h.trans ((congrArg (g.left.app (op ⦋1⦌)).hom coordinate_input).trans g_input)
private theorem t_last_detected : edgeDetector ((Q.left.δ (2 : Fin 3)).hom t) = 0 := by
  have h := congrArg (fun a => a.hom input) (triangle_last_face s f g hQ)
  change (Q.left.δ (2 : Fin 3)).hom t = (baseEdge s f g hQ).hom
    ((Q.left.δ (1 : Fin 2)).hom ((coordinate s).hom input)) at h
  have he := congrArg (fun a => a.hom (p₀ (2 : A))) (baseEdge_one_face s f g hQ)
  change (Q.left.δ (1 : Fin 2)).hom ((baseEdge s f g hQ).hom (p₀ (2 : A))) =
    p₀ (2 : A) at he
  exact (congrArg edgeDetector h).trans
    ((congrArg (fun z => edgeDetector ((baseEdge s f g hQ).hom z))
      ((congrArg (Q.left.δ (1 : Fin 2)).hom coordinate_input).trans q_last_face)).trans
        ((congrArg freeZero he).trans (freeZero_point 2)))
private theorem t_augmentation : (Q.hom.app (op ⦋2⦌)).hom t = (2 : A) := by
  have h := congrArg (fun a => a.hom input) (triangle_augmentation s f g hQ)
  change (Q.hom.app (op ⦋2⦌)).hom t =
    (Q.hom.app (op ⦋1⦌)).hom ((coordinate s).hom input) at h
  exact h.trans ((congrArg (Q.hom.app (op ⦋1⦌)).hom coordinate_input).trans q_augmentation)
private abbrev middle := (Q.left.δ (1 : Fin 3)).hom t
private theorem middle_zero : freeZero ((Q.left.δ (0 : Fin 2)).hom middle) = 2 := by
  have h := congrArg (fun a => a.hom t)
    (Q.left.δ_comp_δ_self (i := (0 : Fin 2)))
  change (Q.left.δ (0 : Fin 2)).hom ((Q.left.δ (0 : Fin 3)).hom t) =
    (Q.left.δ (0 : Fin 2)).hom middle at h
  exact (congrArg freeZero h).symm.trans
    ((congrArg (fun z => freeZero ((Q.left.δ (0 : Fin 2)).hom z)) t_zero).trans
      ((congrArg freeZero (map_ofNat (Q.left.δ (0 : Fin 2)).hom 2)).trans
        (map_ofNat freeZero 2)))
private theorem middle_last : freeZero ((Q.left.δ (1 : Fin 2)).hom middle) = 0 := by
  have h := congrArg (fun a => a.hom t)
    (Q.left.δ_comp_δ_self (i := (1 : Fin 2)))
  change (Q.left.δ (1 : Fin 2)).hom middle =
    (Q.left.δ (1 : Fin 2)).hom ((Q.left.δ (2 : Fin 3)).hom t) at h
  exact (congrArg freeZero h).trans t_last_detected

example : q ∈ U.nonDegenerate 1 := q_nonDegenerate
example : (Q.left.δ (0 : Fin 3)).hom t = (2 : Q.left.obj (op ⦋1⦌)) := t_zero
example : edgeDetector ((Q.left.δ (2 : Fin 3)).hom t) = 0 := t_last_detected
example : evaluation ((Q.hom.app (op ⦋2⦌)).hom t) = (2 : k) :=
  (congrArg evaluation t_augmentation).trans (map_ofNat evaluation 2)
example : t ≠ 0 := by
  intro h
  have hv := congrArg (fun z => evaluation ((Q.hom.app (op ⦋2⦌)).hom z)) h
  rw [t_augmentation, map_ofNat, map_zero, map_zero] at hv
  norm_num at hv
example : freeZero ((Q.left.δ (0 : Fin 2)).hom middle -
    (Q.left.δ (1 : Fin 2)).hom middle) = (2 : k) := by
  rw [map_sub, middle_zero, middle_last, sub_zero]
example : (Q.left.δ (0 : Fin 2)).hom middle -
    (Q.left.δ (1 : Fin 2)).hom middle ≠ 0 := by
  intro h
  have hv := congrArg freeZero h
  rw [map_sub, middle_zero, middle_last, sub_zero, map_zero] at hv
  norm_num at hv

end FirstNondegenerateTriangleTests

end
