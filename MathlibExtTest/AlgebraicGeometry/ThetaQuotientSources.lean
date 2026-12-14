/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ThetaQuotientSources
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Checks for the normalized multiplicative-group actions

The contracting action on the affine line and the weight `(1, -1)` action on the nodal surface
exist over every base ring, including a degenerate node `st = 0`. On points, the contracting
action multiplies the coordinate `X` by the coordinate `T`, and the nodal action scales `s` by
`T` and `t` by `T⁻¹`.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.ThetaQuotientSources

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonObj
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ThetaQuotientSources
open WantedExt.AlgebraicGeometry.ThetaQuotientSources

open scoped TensorProduct

/-- The contracting action exists over `ℤ`, and its action map is the contracting map. -/
example : (contractingAction ℤ).action.smul.left = contractingMap ℤ :=
  (contractingAction ℤ).map_normalized

/-- The nodal action exists for the degenerate node `st = 0`. -/
example : OppositeWeightAction ℤ 0 := oppositeWeightAction ℤ 0

/-- Θ-valued points can be formed with the constructed contracting action. -/
example (R : Type) [CommRing R] (T : Over (Spec (.of R))) : Type _ :=
  ThetaObject R (contractingAction R) T

/-- The coaction of the nodal action on its two coordinates. -/
example (R : Type) [CommRing R] (π : R) :
    (oppositeWeightAction R π).coaction (nodeS R π) =
        (LaurentPolynomial.T 1 : LaurentPolynomial R) ⊗ₜ[R] nodeS R π ∧
      (oppositeWeightAction R π).coaction (nodeT R π) =
        (LaurentPolynomial.T (-1) : LaurentPolynomial R) ⊗ₜ[R] nodeT R π :=
  ⟨oppositeCoaction_nodeS R π, oppositeCoaction_nodeT R π⟩

/-- On points, the contracting action multiplies the coordinate `X` by the coordinate `T`. -/
example (R : Type) [CommRing R] {Y : Over (Spec (.of R))} (g : Y ⟶ multiplicativeGroup R)
    (x : Y ⟶ affineLine R) :
    letI := contractingModObj R
    coordinate (g • x).left Polynomial.X =
      coordinate g.left (LaurentPolynomial.T 1) * coordinate x.left Polynomial.X :=
  (coordinate_comp_contractingMap R
      (pullback.lift g.left x.left ((Over.w g).trans (Over.w x).symm))).trans
    (congrArg₂ (· * ·)
      (congrArg (fun f => coordinate f (LaurentPolynomial.T 1)) (pullback.lift_fst _ _ _))
      (congrArg (fun f => coordinate f Polynomial.X) (pullback.lift_snd _ _ _)))

/-- On points, the nodal action scales `t` by the coordinate `T⁻¹`. -/
example (R : Type) [CommRing R] (π : R) {Y : Over (Spec (.of R))}
    (g : Y ⟶ multiplicativeGroup R) (x : Y ⟶ nodeSurface R π) :
    letI := oppositeModObj R π
    coordinate (g • x).left (nodeT R π) =
      coordinate g.left (LaurentPolynomial.T (-1)) * coordinate x.left (nodeT R π) :=
  (coordinate_comp_oppositeMap R π
      (pullback.lift g.left x.left ((Over.w g).trans (Over.w x).symm))).2.trans
    (congrArg₂ (· * ·)
      (congrArg (fun f => coordinate f (LaurentPolynomial.T (-1))) (pullback.lift_fst _ _ _))
      (congrArg (fun f => coordinate f (nodeT R π)) (pullback.lift_snd _ _ _)))

/-- The unit of `𝔾ₘ` acts trivially on points of the affine line. -/
example (R : Type) [CommRing R] {Y : Over (Spec (.of R))} (x : Y ⟶ affineLine R) :
    letI := contractingModObj R
    (1 : Y ⟶ multiplicativeGroup R) • x = x :=
  letI := contractingModObj R
  one_smul _ x

end MathlibExtTest.AlgebraicGeometry.ThetaQuotientSources
