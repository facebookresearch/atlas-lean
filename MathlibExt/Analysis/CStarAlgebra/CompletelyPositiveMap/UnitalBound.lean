/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.FiniteGram
public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.Bounded
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Tactic.NoncommRing

/-!
# Contractivity of unital completely positive maps

A unital completely positive map between complex C-star algebras preserves
adjoints, satisfies the Schwarz inequality, and is contractive. These estimates
use the existing star-compatible orders and allow zero coefficient algebras.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped CStarAlgebra BigOperators

namespace CompletelyPositiveMap

universe uA uB
variable {A : Type uA} {B : Type uB} [CStarAlgebra A] [CStarAlgebra B]
variable [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

/-- For complex C-star algebras A and B with orders compatible with the star operation, a
completely positive map φ : A → B preserves adjoints: φ(a*) = φ(a)* for every a. -/
theorem map_star_of_cstarAlgebra (phi : A →CP B) (a : A) :
    phi (star a) = star (phi a) := by
  let v : Fin 2 → A := ![1, a]
  let G : CStarMatrix (Fin 2) (Fin 2) A :=
    CStarMatrix.ofMatrix (Matrix.of fun i j => star (v i) * v j)
  have hG : 0 ≤ G := CStarMatrix.gram_nonneg v
  have hP : 0 ≤ G.map phi := phi.map_cstarMatrix_nonneg G hG
  have hEntry := congrArg
    (fun P : CStarMatrix (Fin 2) (Fin 2) B => P 1 0) hP.isSelfAdjoint.star_eq
  simpa only [CStarMatrix.star_apply, CStarMatrix.map_apply, G,
    CStarMatrix.ofMatrix_apply, Matrix.of_apply, v, Matrix.cons_val_zero,
    Matrix.cons_val_one, star_one, one_mul, mul_one] using hEntry.symm

/-- Let A and B be complex C-star algebras with orders compatible with star. If φ : A → B is
completely positive and φ(1) = 1, then φ(a)* φ(a) ≤ φ(a* a) for every a. -/
theorem star_mul_self_le_map_star_mul_self_of_unital
    (phi : A →CP B) (hUnit : phi 1 = 1) (a : A) :
    star (phi a) * phi a ≤ phi (star a * a) := by
  have hGram := phi.finite_gram_nonneg
    (a := (![a, 1] : Fin 2 → A)) (b := (![1, -phi a] : Fin 2 → B))
  have hExpression :
      (∑ i : Fin 2, ∑ j : Fin 2,
        star ((![1, -phi a] : Fin 2 → B) i) *
          phi (star ((![a, 1] : Fin 2 → A) i) * (![a, 1] : Fin 2 → A) j) *
          (![1, -phi a] : Fin 2 → B) j) =
        phi (star a * a) - star (phi a) * phi a := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_one, star_neg, one_mul, mul_one, hUnit, map_star_of_cstarAlgebra]
    noncomm_ring
  rw [hExpression] at hGram
  exact sub_nonneg.mp hGram

/-- For complex C-star algebras A and B with orders compatible with star, a completely positive
map φ with φ(1) = 1 satisfies ‖φ(a)‖ ≤ ‖a‖ for every a. Zero algebras are allowed. -/
theorem norm_apply_le_of_unital (phi : A →CP B) (hUnit : phi 1 = 1) (a : A) :
    ‖phi a‖ ≤ ‖a‖ := by
  have hUnitNorm : ‖(1 : B)‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial B with hB | hB
    · let : Subsingleton B := hB
      have hOne : (1 : B) = 0 := Subsingleton.elim _ _
      rw [hOne, norm_zero]
      exact zero_le_one
    · let : Nontrivial B := hB
      simp
  have hOrder := star_mul_self_le_map_star_mul_self_of_unital phi hUnit a
  have hNorm := CStarAlgebra.norm_le_norm_of_le_of_nonneg hOrder
    (star_mul_self_nonneg (phi a))
  have hPositiveBound := PositiveLinearMap.norm_apply_le_of_nonneg
    (PositiveLinearMap.ofClass phi) (star a * a) (star_mul_self_nonneg a)
  have hOne : ‖(PositiveLinearMap.ofClass phi) 1‖ ≤ 1 := by
    change ‖phi 1‖ ≤ 1
    simpa only [hUnit] using hUnitNorm
  have hBound : ‖phi (star a * a)‖ ≤ ‖a‖ ^ 2 := by
    calc
      ‖phi (star a * a)‖ ≤ ‖(PositiveLinearMap.ofClass phi) 1‖ * ‖star a * a‖ :=
        hPositiveBound
      _ ≤ 1 * ‖star a * a‖ := mul_le_mul_of_nonneg_right hOne (norm_nonneg _)
      _ = ‖a‖ ^ 2 := by rw [one_mul, CStarRing.norm_star_mul_self, pow_two]
  rw [CStarRing.norm_star_mul_self] at hNorm
  have hSquare : ‖phi a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    simpa only [pow_two] using hNorm.trans hBound
  nlinarith [norm_nonneg (phi a), norm_nonneg a]

/-- For complex C-star algebras A and B with orders compatible with star, let φ : A → B be
completely positive with φ(1) = 1. Its associated continuous complex-linear map has operator
norm at most one. -/
theorem norm_toContinuousLinearMap_le_one_of_unital
    (phi : A →CP B) (hUnit : phi 1 = 1) : ‖phi.toContinuousLinearMap‖ ≤ 1 :=
  norm_toContinuousLinearMap_le_one phi (norm_apply_le_of_unital phi hUnit)

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
/-- For complex C-star algebras A and B in their canonical spectral orders, a completely positive
map φ with φ(1) = 1 satisfies ‖φ(a)‖ ≤ ‖a‖ for every a. -/
theorem norm_canonical_apply_le_of_unital
    (phi : Canonical A B) (hUnit : phi 1 = 1) (a : A) : ‖phi a‖ ≤ ‖a‖ := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let : PartialOrder B := CStarAlgebra.spectralOrder B
  let : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  exact norm_apply_le_of_unital phi hUnit a

end CompletelyPositiveMap
