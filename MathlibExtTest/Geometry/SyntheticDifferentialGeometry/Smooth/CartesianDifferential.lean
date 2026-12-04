/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Smooth.CartesianDifferential
import MathlibExt.CategoryTheory.Differential.AdditiveSubcategory
import Mathlib.Tactic.NormNum

/-!
# Consumers of the smooth differential category

These checks use the actual smooth derivative arrows, not a supplied differential certificate.
The identity distinguishes direction from base point, the square is nonlinear, and the two
orders of composition with translation have different derivatives. Mixed-variable and
second-differential checks use the same Euclidean coordinate transports as the model.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory CartesianDifferentialCategory
open SyntheticDifferentialGeometry.Smooth
open scoped BigOperators ContDiff Manifold

namespace SmoothDifferentialTest

noncomputable section

section AnalyticHelpers

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma fderiv_precomp_apply (f : F → G) (L : E →L[ℝ] F) (v x : E)
    (hf : DifferentiableAt ℝ f (L x)) :
    fderiv ℝ (f ∘ L) x v = fderiv ℝ f (L x) (L v) := by
  rw [fderiv_comp x hf L.differentiableAt, ContinuousLinearMap.fderiv]
  rfl

private lemma fderiv_postcomp_apply (f : E → F) (L : F →L[ℝ] G) (v x : E)
    (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (L ∘ f) x v = L (fderiv ℝ f x v) := by
  rw [fderiv_comp x L.differentiableAt hf, ContinuousLinearMap.fderiv]
  rfl

end AnalyticHelpers

private abbrev line : CartesianSpace := 1

private def scalarEquiv : line.Carrier ≃L[ℝ] ℝ :=
  PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)

private def point (x : ℝ) : line.Carrier := scalarEquiv.symm x

@[simp] private lemma scalarEquiv_point (x : ℝ) : scalarEquiv (point x) = x :=
  scalarEquiv.apply_symm_apply x

@[simp] private lemma point_scalarEquiv (x : line.Carrier) : point (scalarEquiv x) = x :=
  scalarEquiv.symm_apply_apply x

private def encode (v x : ℝ) : (line ⊗ line).Carrier :=
  EuclideanSpace.finAddEquivProd.symm (point v, point x)

private def liftScalar (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : line ⟶ line :=
  ⟨scalarEquiv.symm ∘ f ∘ scalarEquiv,
    (scalarEquiv.symm.contDiff.comp (hf.comp scalarEquiv.contDiff)).contMDiff⟩

@[simp] private lemma liftScalar_point (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    liftScalar f hf (point x) = point (f x) := by
  change scalarEquiv.symm (f (scalarEquiv (point x))) = point (f x)
  rw [scalarEquiv_point]
  rfl

private lemma liftScalar_differential (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (v x : ℝ) :
    scalarEquiv (CartesianSpace.smoothDifferential (liftScalar f hf) (encode v x)) =
      fderiv ℝ f x v := by
  rw [encode, CartesianSpace.smoothDifferential_pair]
  have hcf : DifferentiableAt ℝ (f ∘ scalarEquiv.toContinuousLinearMap) (point x) :=
    ((hf.comp scalarEquiv.contDiff).differentiable (by simp)).differentiableAt
  change scalarEquiv (fderiv ℝ
    (scalarEquiv.symm.toContinuousLinearMap ∘ (f ∘ scalarEquiv.toContinuousLinearMap))
    (point x) (point v)) = _
  rw [fderiv_postcomp_apply _ scalarEquiv.symm.toContinuousLinearMap _ _ hcf]
  change fderiv ℝ (f ∘ scalarEquiv.toContinuousLinearMap) (point x) (point v) = _
  rw [fderiv_precomp_apply f scalarEquiv.toContinuousLinearMap _ _ (by
    simpa only [ContinuousLinearEquiv.coe_coe, scalarEquiv_point] using
      (hf.differentiable (by simp)).differentiableAt)]
  simp only [ContinuousLinearEquiv.coe_coe, scalarEquiv_point]

private lemma liftScalar_differential_value (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (v x : ℝ) :
    CartesianSpace.smoothDifferential (liftScalar f hf) (encode v x) =
      point (fderiv ℝ f x v) := by
  apply scalarEquiv.injective
  rw [liftScalar_differential, scalarEquiv_point]

private def square : line ⟶ line :=
  liftScalar (fun x ↦ x * x) (contDiff_id.mul contDiff_id)

private def translation : line ⟶ line :=
  liftScalar (fun x ↦ x + 1) (contDiff_id.add contDiff_const)

private lemma real_square_differential (v x : ℝ) :
    fderiv ℝ (fun y : ℝ ↦ y * y) x v = (2 * x) * v := by
  rw [fderiv_fun_mul differentiableAt_id differentiableAt_id, fderiv_fun_id]
  change x * v + x * v = (2 * x) * v
  ring

private lemma real_translation_differential (v x : ℝ) :
    fderiv ℝ (fun y : ℝ ↦ y + 1) x v = v := by
  simp

example : CartesianMonoidalCategory CartesianSpace := inferInstance
example : LeftAdditive CartesianSpace := inferInstance
example : CartesianLeftAdditive CartesianSpace := inferInstance
example : CartesianDifferentialCategory CartesianSpace := inferInstance

-- Unequal direction and base point: reversing the two blocks changes this result.
example : scalarEquiv (differential (𝟙 line) (encode 2 7)) = 2 := by
  rw [differential_id, CartesianSpace.fst_apply]
  simp only [encode, ContinuousLinearEquiv.apply_symm_apply, scalarEquiv_point]

example : scalarEquiv (snd line line (encode 2 7)) = 7 := by
  rw [CartesianSpace.snd_apply]
  simp only [encode, ContinuousLinearEquiv.apply_symm_apply, scalarEquiv_point]

example : scalarEquiv (CartesianSpace.smoothDifferential square (encode 2 3)) = 12 := by
  rw [square, liftScalar_differential, real_square_differential]
  norm_num

example : scalarEquiv (CartesianSpace.smoothDifferential translation (encode 2 3)) = 2 := by
  rw [translation, liftScalar_differential, real_translation_differential]

-- The sum of two constant-one maps becomes constant two; the square sends it to four,
-- whereas squaring each one separately and adding gives two.
example : ¬ IsAdditive square := by
  intro h
  let oneMap : line ⟶ line := CartesianSpace.constant line line (point 1)
  have h' := congrArg (fun f : line ⟶ line ↦ scalarEquiv (f (point 0)))
    (h.add_comp oneMap oneMap)
  change scalarEquiv (square (point 1 + point 1)) =
    scalarEquiv (square (point 1) + square (point 1)) at h'
  have hp : point 1 + point 1 = point 2 := by
    apply scalarEquiv.injective
    simp only [map_add, scalarEquiv_point]
    norm_num
  rw [hp] at h'
  simp [square, liftScalar_point, map_add] at h'
  norm_num at h'

private lemma class_chain_rule (f g : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (v x : ℝ) :
    scalarEquiv (differential (liftScalar f hf ≫ liftScalar g hg) (encode v x)) =
      fderiv ℝ g (f x) (fderiv ℝ f x v) := by
  rw [differential_comp]
  change scalarEquiv (CartesianSpace.smoothDifferential (liftScalar g hg)
    (EuclideanSpace.finAddEquivProd.symm
      (CartesianSpace.smoothDifferential (liftScalar f hf) (encode v x),
        liftScalar f hf (snd line line (encode v x))))) = _
  rw [liftScalar_differential_value, CartesianSpace.snd_apply]
  simp only [encode, ContinuousLinearEquiv.apply_symm_apply, liftScalar_point]
  exact liftScalar_differential g hg _ _

example : scalarEquiv (differential (translation ≫ square) (encode 2 3)) = 16 := by
  rw [translation, square, class_chain_rule, real_translation_differential,
    real_square_differential]
  norm_num

example : scalarEquiv (differential (square ≫ translation) (encode 2 3)) = 12 := by
  rw [translation, square, class_chain_rule, real_translation_differential,
    real_square_differential]
  norm_num

example {X Y : CartesianSpace} (f : X ⟶ Y) (q : (X ⊗ X).Carrier) :
    CartesianSpace.smoothDifferential f q =
      fderiv ℝ f (EuclideanSpace.finAddEquivProd q).2 (EuclideanSpace.finAddEquivProd q).1 :=
  CartesianSpace.smoothDifferential_apply f q

example {T X Y : CartesianSpace} (f : T ⟶ X) (g : T ⟶ Y) (q : T.Carrier) :
    lift f g q = EuclideanSpace.finAddEquivProd.symm (f q, g q) :=
  CartesianSpace.lift_apply f g q

example {X Y : CartesianSpace} (f : X ⟶ Y) (a b v x : X.Carrier) :
    CartesianSpace.smoothDifferential (CartesianSpace.smoothDifferential f)
        (EuclideanSpace.finAddEquivProd.symm
          (EuclideanSpace.finAddEquivProd.symm (a, b),
            EuclideanSpace.finAddEquivProd.symm (v, x))) =
      fderiv ℝ f x a + fderiv ℝ (fderiv ℝ f) x b v :=
  CartesianSpace.secondDifferential_pair f a b v x

example {X Y : CartesianSpace} (f : X ⟶ Y) (v x : X.Carrier) (j : Fin Y.dimension) :
    CartesianSpace.smoothDifferential f (EuclideanSpace.finAddEquivProd.symm (v, x)) j =
      ∑ i : Fin X.dimension,
        fderiv ℝ (fun y ↦ f y j) x (EuclideanSpace.single i 1) * v i :=
  CartesianSpace.differential_coordinate f v x j

-- The null-dimensional input is included in the differential instance
-- and in the Jacobian formula.
example : CartesianSpace.smoothDifferential (CartesianSpace.constant 0 line (point 5))
    (EuclideanSpace.finAddEquivProd.symm (0, 0)) = 0 := by
  rw [CartesianSpace.smoothDifferential_pair]
  simp [CartesianSpace.constant]

example {X Y : CartesianSpace} (f : X ⟶ Y) : differential f =
    CartesianSpace.smoothDifferential f := CartesianSpace.differential_eq f

private def pairEquiv : (line ⊗ line).Carrier ≃L[ℝ] ℝ × ℝ :=
  EuclideanSpace.finAddEquivProd.trans (scalarEquiv.prodCongr scalarEquiv)

@[simp] private lemma pairEquiv_encode (v x : ℝ) : pairEquiv (encode v x) = (v, x) := by
  change (scalarEquiv (EuclideanSpace.finAddEquivProd (encode v x)).1,
    scalarEquiv (EuclideanSpace.finAddEquivProd (encode v x)).2) = (v, x)
  rw [encode, ContinuousLinearEquiv.apply_symm_apply]
  simp only [scalarEquiv_point]

private lemma encode_pairEquiv (q : (line ⊗ line).Carrier) :
    encode (pairEquiv q).1 (pairEquiv q).2 = q := by
  apply pairEquiv.injective
  rw [pairEquiv_encode]

private def multiply : line ⊗ line ⟶ line :=
  ⟨fun q ↦ scalarEquiv.symm ((pairEquiv q).1 * (pairEquiv q).2),
    (scalarEquiv.symm.contDiff.comp
      ((contDiff_fst.mul contDiff_snd).comp pairEquiv.contDiff)).contMDiff⟩

@[simp] private lemma multiply_encode (v x : ℝ) : multiply (encode v x) = point (v * x) := by
  change scalarEquiv.symm ((pairEquiv (encode v x)).1 * (pairEquiv (encode v x)).2) = _
  rw [pairEquiv_encode]
  rfl

private lemma multiply_differential (a b v x : ℝ) :
    scalarEquiv (CartesianSpace.smoothDifferential multiply
      (EuclideanSpace.finAddEquivProd.symm (encode a b, encode v x))) = v * b + x * a := by
  rw [CartesianSpace.smoothDifferential_pair]
  have hprod : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.1 * p.2) :=
    contDiff_fst.mul contDiff_snd
  have hcf : DifferentiableAt ℝ
      ((fun p : ℝ × ℝ ↦ p.1 * p.2) ∘ pairEquiv.toContinuousLinearMap) (encode v x) :=
    ((hprod.comp pairEquiv.contDiff).differentiable (by simp)).differentiableAt
  change scalarEquiv (fderiv ℝ
    (scalarEquiv.symm.toContinuousLinearMap ∘
      ((fun p : ℝ × ℝ ↦ p.1 * p.2) ∘ pairEquiv.toContinuousLinearMap))
    (encode v x) (encode a b)) = _
  rw [fderiv_postcomp_apply _ scalarEquiv.symm.toContinuousLinearMap _ _ hcf]
  change fderiv ℝ ((fun p : ℝ × ℝ ↦ p.1 * p.2) ∘ pairEquiv.toContinuousLinearMap)
    (encode v x) (encode a b) = _
  rw [fderiv_precomp_apply _ pairEquiv.toContinuousLinearMap _ _
    (hprod.differentiable (by simp)).differentiableAt]
  simp only [ContinuousLinearEquiv.coe_coe, pairEquiv_encode]
  change fderiv ℝ (fun p : ℝ × ℝ ↦ p.1 * p.2) (v, x) (a, b) = _
  rw [fderiv_fun_mul differentiableAt_fst differentiableAt_snd]
  simp [fderiv_fst, fderiv_snd]

-- This is a genuinely mixed-variable smooth arrow, with unequal coordinates and directions.
example : scalarEquiv (differential multiply
    (EuclideanSpace.finAddEquivProd.symm (encode 2 3, encode 5 7))) = 29 := by
  rw [CartesianSpace.differential_eq, multiply_differential]
  norm_num

private lemma differential_square : differential square = 2 • multiply := by
  apply ContMDiffMap.ext
  intro q
  change CartesianSpace.smoothDifferential square q = (2 • multiply) q
  apply scalarEquiv.injective
  let v := (pairEquiv q).1
  let x := (pairEquiv q).2
  have hq : encode v x = q := encode_pairEquiv q
  rw [← hq, square, liftScalar_differential, real_square_differential]
  change 2 * x * v = scalarEquiv (2 • multiply (encode v x))
  rw [map_nsmul, multiply_encode, scalarEquiv_point]
  simp only [two_nsmul]
  ring

private lemma second_square_value (a b v x : ℝ) :
    scalarEquiv (differential (differential square)
      (EuclideanSpace.finAddEquivProd.symm (encode a b, encode v x))) =
      2 * (v * b + x * a) := by
  rw [differential_square, differential_nsmul]
  change scalarEquiv (2 • CartesianSpace.smoothDifferential multiply
    (EuclideanSpace.finAddEquivProd.symm (encode a b, encode v x))) = _
  rw [map_nsmul, multiply_differential]
  simp only [two_nsmul]
  ring

-- CD6 at nonzero first derivative: the unused direction 5 is different from direction 2.
example : scalarEquiv (differential (differential square)
    (EuclideanSpace.finAddEquivProd.symm (encode 2 0, encode 5 3))) = 12 := by
  rw [second_square_value]
  norm_num

-- CD7 has a nonzero value, and both orders of the two mixed directions are tested.
example : scalarEquiv (differential (differential square)
    (EuclideanSpace.finAddEquivProd.symm (encode 0 2, encode 5 3))) = 20 := by
  rw [second_square_value]
  norm_num

example : scalarEquiv (differential (differential square)
    (EuclideanSpace.finAddEquivProd.symm (encode 0 5, encode 2 3))) = 20 := by
  rw [second_square_value]
  norm_num

-- Both summands of the full second formula are nonzero here.
example : scalarEquiv (differential (differential square)
    (EuclideanSpace.finAddEquivProd.symm (encode 3 2, encode 5 7))) = 62 := by
  rw [second_square_value]
  norm_num

example {X Y : CartesianSpace} (f : X ⟶ Y) (v x : X.Carrier) :
    ∃ model : CartesianDifferentialCategory CartesianSpace,
      @CartesianDifferentialCategory.differential CartesianSpace _ _ _ _ model X Y f
        (EuclideanSpace.finAddEquivProd.symm (v, x)) = fderiv ℝ f x v := by
  obtain ⟨model, hD, _⟩ := CartesianSpace.smooth_cartesian_differential_category
  exact ⟨model, hD f v x⟩

example {X Y : CartesianSpace} (f : X ⟶ Y) (v x : X.Carrier) (j : Fin Y.dimension) :
    ∃ model : CartesianDifferentialCategory CartesianSpace,
      @CartesianDifferentialCategory.differential CartesianSpace _ _ _ _ model X Y f
        (EuclideanSpace.finAddEquivProd.symm (v, x)) j =
          ∑ i : Fin X.dimension,
            fderiv ℝ (fun y ↦ f y j) x (EuclideanSpace.single i 1) * v i := by
  obtain ⟨model, _, hJ⟩ := CartesianSpace.smooth_cartesian_differential_category
  exact ⟨model, hJ f v x j⟩

open SyntheticDifferentialGeometry.Smooth.CartesianSpace in
#print axioms smooth_cartesian_differential_category
#print axioms SyntheticDifferentialGeometry.Smooth.CartesianSpace.instCartesianDifferentialCategory
#print axioms SyntheticDifferentialGeometry.Smooth.CartesianSpace.secondDifferential_pair
#print axioms SyntheticDifferentialGeometry.Smooth.CartesianSpace.differential_coordinate

end

end SmoothDifferentialTest
