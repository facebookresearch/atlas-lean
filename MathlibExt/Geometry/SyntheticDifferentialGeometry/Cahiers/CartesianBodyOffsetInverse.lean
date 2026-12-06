/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianBodyOffsetProduct

/-!
# Inverses in Cartesian body and offset coordinates

With the factorization convention `v * g⁎`, the inverse has body `g.symm` and residual
`(g⁎)⁻¹ * v⁻¹ * g⁎`. All products and inverses on the algebra side are native operations
of the algebra equivalences.
-/

public section

noncomputable section

open scoped ContDiff TensorProduct
open ContDiffTaylor

namespace SyntheticDifferentialGeometry.Cahiers

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "S(" d ")" => smoothFunctions E(d)
local notation "F(" d ", " W ")" => S(d) ⊗[ℝ] W

variable {d : ℕ} {W ι : Type*} [CommRing W] [Algebra ℝ W]
local notation "B(" g ")" => smoothBodyTensorEquiv (W := W) (Subtype.val g)
  (And.left (Subtype.property g)) (And.right (Subtype.property g))

/-- The same native smooth equivalence with its two directions interchanged. -/
def smoothCartesianEquivSymm (g : SmoothCartesianEquiv d) : SmoothCartesianEquiv d :=
  ⟨g.val.symm, g.property.2, g.property.1⟩

/-- The underlying native equivalence is the inverse of the original equivalence. -/
@[simp]
theorem smoothCartesianEquivSymm_val (g : SmoothCartesianEquiv d) :
    (smoothCartesianEquivSymm g).val = g.val.symm := by rfl

/-- The underlying map of the inverse smooth equivalence. -/
@[simp]
theorem smoothCartesianEquivSymm_apply (g : SmoothCartesianEquiv d) (x : E(d)) :
    (smoothCartesianEquivSymm g).val x = g.val.symm x := by rfl

/-- The actual inverse algebra automorphism still fixes the coefficient inclusion. -/
def coefficientFixedAutInverse (u : CoefficientFixedAut d W) : CoefficientFixedAut d W :=
  ⟨u.val⁻¹, by
    apply AlgHom.ext
    intro w
    apply u.val.injective
    change u.val (u.val.symm (Algebra.TensorProduct.includeRight w)) =
      u.val (Algebra.TensorProduct.includeRight w)
    rw [u.val.apply_symm_apply]
    exact (AlgHom.congr_fun u.property w).symm⟩

/-- Forgetting coefficient fixation gives native inversion. -/
@[simp]
theorem coefficientFixedAutInverse_val (u : CoefficientFixedAut d W) :
    (coefficientFixedAutInverse u).val = u.val⁻¹ := by rfl

variable (α : W →ₐ[ℝ] ℝ) [Finite ι] (basis : Module.Basis ι ℝ W)
variable (hα : RingHom.ker α.toRingHom ^ (1 + 1) = ⊥)

/-- The literal factors of the inverse. Invert the ordinary body and conjugate the inverse
residual by the inverse body's thickening. -/
theorem coefficientFixedAutFactorEquiv_inverse (u : CoefficientFixedAut d W) :
    let e := coefficientFixedAutFactorEquiv α basis hα
    let p := e u
    let h := smoothCartesianEquivSymm p.1
    e (coefficientFixedAutInverse u) =
      (h, identityBodyConj α h.val h.property.1 h.property.2 p.2⁻¹) := by
  intro e p h
  let v := identityBodyConj α h.val h.property.1 h.property.2 p.2⁻¹
  have hassemble : coefficientFixedAutOfFactors α p.1 p.2 = u := by
    calc
      coefficientFixedAutOfFactors α p.1 p.2 = e.symm (p.1, p.2) :=
        (coefficientFixedAutFactorEquiv_symm_apply α basis hα _ _).symm
      _ = u := e.symm_apply_apply u
  have hu : u.val = p.2.val * B(p.1) := by
    rw [← hassemble, coefficientFixedAutOfFactors_val]
  have hb : B(h) = (B(p.1))⁻¹ :=
    (smoothBodyTensorEquiv_symm p.1.val p.1.property.1 p.1.property.2).symm
  have he : coefficientFixedAutInverse u = e.symm (h, v) := by
    rw [show e.symm (h, v) = coefficientFixedAutOfFactors α h v from
      coefficientFixedAutFactorEquiv_symm_apply α basis hα h v]
    apply Subtype.ext
    rw [coefficientFixedAutInverse_val, coefficientFixedAutOfFactors_val]
    change u.val⁻¹ = (identityBodyConj α h.val h.property.1 h.property.2 p.2⁻¹).val * B(h)
    rw [identityBodyConj_val, hb, hu, mul_inv_rev]
    change (B(p.1))⁻¹ * p.2.val⁻¹ =
      (B(p.1))⁻¹ * p.2.val⁻¹ * ((B(p.1))⁻¹)⁻¹ * (B(p.1))⁻¹
    simp [mul_assoc]
  change e (coefficientFixedAutInverse u) = (h, v)
  rw [he, Equiv.apply_symm_apply]

private local instance tensorCommRing (d : ℕ) : CommRing F(d, W) :=
  Algebra.TensorProduct.instCommRing

/-- In additive-offset coordinates, the inverse residual is the negative offset transported
along the inverse body and multiplied by the Jacobian of the forward body there. -/
theorem coefficientFixedAutFactorEquiv_inverse_offset_val (u : CoefficientFixedAut d W)
    (i : Fin d) :
    let e := coefficientFixedAutFactorEquiv α basis hα
    let p := e u
    let h := smoothCartesianEquivSymm p.1
    let q := identityBodyAutOffsetEquiv α basis hα
    ((q (e (coefficientFixedAutInverse u)).2).toAdd i).val =
      -∑ j : Fin d, (bodyJacobianEntry h.property.1 h.property.2 i j ⊗ₜ[ℝ] (1 : W)) *
        Algebra.TensorProduct.map (smoothPullback h.val h.property.1) (AlgHom.id ℝ W)
          ((q p.2).toAdd j).val := by
  intro e p h q
  have he := coefficientFixedAutFactorEquiv_inverse α basis hα u
  change e (coefficientFixedAutInverse u) =
    (h, identityBodyConj α h.val h.property.1 h.property.2 p.2⁻¹) at he
  rw [he]
  have ht := identityBodyConj_offset_val α h.val h.property.1 h.property.2 basis hα p.2⁻¹ i
  change ((q (identityBodyConj α h.val h.property.1 h.property.2 p.2⁻¹)).toAdd i).val = _
  rw [ht]
  change (∑ j : Fin d, _ * Algebra.TensorProduct.map (smoothPullback h.val h.property.1)
    (AlgHom.id ℝ W) ((q p.2⁻¹).toAdd j).val) = _
  rw [map_inv, toAdd_inv, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change _ * Algebra.TensorProduct.map (smoothPullback h.val h.property.1)
    (AlgHom.id ℝ W) (-((q p.2).toAdd j).val) = _
  rw [map_neg, mul_neg]

end SyntheticDifferentialGeometry.Cahiers
