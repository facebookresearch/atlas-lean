/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointTransport
import Mathlib.Tactic.Ring

/-!
# Variable changes fixing a Weierstrass curve

Let `W` be a Weierstrass curve over a field `F`. The variable changes `C = (u, r, s, t)` over `F`
act on Weierstrass curves (`C • W`), and those with `C • W = W` form the stabilizer subgroup
`MulAction.stabilizer (VariableChange F) W`. This file shows:

* `WeierstrassCurve.stabilizerAddEquiv`: each `C` in the stabilizer induces an additive
  automorphism of the group `W(F)` of nonsingular `F`-points of `W` (the point at infinity
  included), which fixes the point at infinity and sends a nonsingular affine point `(x, y)` to
  `(u² x + r, u³ y + u² s x + t)` (`WeierstrassCurve.stabilizerAddEquiv_some`); it is the
  additive equivalence `WeierstrassCurve.Affine.Point.variableChangeAddEquiv` of `C • W = W` with
  `W`, composed with `WeierstrassCurve.pointAddEquivOfEq`;
* `WeierstrassCurve.negVariableChange`: over any commutative ring, the variable change
  `C₋ = (-1, 0, -a₁, -a₃)` fixes `W` (`WeierstrassCurve.negVariableChange_smul`); over a field, the
  automorphism of `W(F)` it induces is negation
  (`WeierstrassCurve.stabilizerAddEquiv_negVariableChange`).

No identity or composition law for `C ↦ stabilizerAddEquiv W C` is proved here (by
`VariableChange.mapAffineCoordinates_mul`, composition would be a right action), and that every
automorphism of an elliptic curve fixing the origin arises from a variable change is not proved
here either.

## References

* J. S. Milne, *Elliptic Curves*, second edition, World Scientific, 2021; author's version
  <https://jmilne.org/math/Books/EC2.pdf>, Chapter II, Theorem 2.4(b), pp. 52–53 (the
  transformation formulas for `u, r, s, t`).
* S. D. Galbraith, *Mathematics of Public Key Cryptography*, version 2.0, Chapter 9,
  <https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf>, Example 9.4.2 (`P ↦ -P` is an
  automorphism of the curve that is not the identity map; on the group of `F`-points it can act
  trivially).
-/

@[expose] public section

namespace WeierstrassCurve

variable {F : Type*} [Field F]

open VariableChange

variable (W : WeierstrassCurve F) [DecidableEq F]

/-- **The automorphism of the points induced by a variable change fixing the curve.** For a
Weierstrass curve `W` over a field `F` and a variable change `C = (u, r, s, t)` in the stabilizer
of `W`, that is, with `C • W = W`, the additive automorphism of the group of nonsingular
`F`-points of `W` (the point at infinity included) that fixes the point at infinity and sends a
nonsingular affine point `(x, y)` to `(u² x + r, u³ y + u² s x + t)`
(`WeierstrassCurve.stabilizerAddEquiv_some`): the additive equivalence
`WeierstrassCurve.Affine.Point.variableChangeAddEquiv` of the points of `C • W = W` with those
of `W`. -/
def stabilizerAddEquiv (C : MulAction.stabilizer (VariableChange F) W) :
    W.toAffine.Point ≃+ W.toAffine.Point :=
  (pointAddEquivOfEq (MulAction.mem_stabilizer_iff.mp C.2).symm).trans
    (Affine.Point.variableChangeAddEquiv C.1 W)

@[simp]
theorem stabilizerAddEquiv_zero (C : MulAction.stabilizer (VariableChange F) W) :
    stabilizerAddEquiv W C 0 = 0 :=
  map_zero _

theorem stabilizerAddEquiv_some (C : MulAction.stabilizer (VariableChange F) W) {x y : F}
    (h : W.toAffine.Nonsingular x y) :
    stabilizerAddEquiv W C (.some x y h) =
      .some ((C.1.u : F) ^ 2 * x + C.1.r)
        ((C.1.u : F) ^ 3 * y + (C.1.u : F) ^ 2 * C.1.s * x + C.1.t)
        ((nonsingular_mapAffineCoordinates_iff C.1 W (x, y)).mp
          ((MulAction.mem_stabilizer_iff.mp C.2).symm ▸ h)) := by
  rw [stabilizerAddEquiv, AddEquiv.trans_apply, pointAddEquivOfEq_some,
    Affine.Point.variableChangeAddEquiv_some]
  rfl

section CommRing

variable {R : Type*} [CommRing R] (V : WeierstrassCurve R)

/-- The variable change `C₋ = (-1, 0, -a₁, -a₃)` of a Weierstrass curve
`y² + a₁ x y + a₃ y = x³ + a₂ x² + a₄ x + a₆` over a commutative ring. -/
def negVariableChange : VariableChange R :=
  ⟨-1, 0, -V.a₁, -V.a₃⟩

/-- Over a commutative ring, the variable change `C₋ = (-1, 0, -a₁, -a₃)` fixes the Weierstrass
curve `y² + a₁ x y + a₃ y = x³ + a₂ x² + a₄ x + a₆`. -/
theorem negVariableChange_smul : negVariableChange V • V = V := by
  have hu : ((negVariableChange V).u⁻¹ : Rˣ) = -1 := by simp [negVariableChange]
  ext
  · rw [variableChange_a₁, hu]; simp [negVariableChange]; ring
  · rw [variableChange_a₂, hu]; simp [negVariableChange]; ring
  · rw [variableChange_a₃, hu]; simp [negVariableChange]; ring
  · rw [variableChange_a₄, hu]; simp [negVariableChange]; ring
  · rw [variableChange_a₆, hu]; simp [negVariableChange]; ring

/-- Over a commutative ring, `C₋ = (-1, 0, -a₁, -a₃)` lies in the stabilizer of the Weierstrass
curve. -/
theorem negVariableChange_mem_stabilizer :
    negVariableChange V ∈ MulAction.stabilizer (VariableChange R) V :=
  MulAction.mem_stabilizer_iff.mpr (negVariableChange_smul V)

end CommRing

/-- **The variable change `(-1, 0, -a₁, -a₃)` induces negation.** For a Weierstrass curve
`W : y² + a₁ x y + a₃ y = x³ + a₂ x² + a₄ x + a₆` over a field `F`, the automorphism induced by
`(-1, 0, -a₁, -a₃)` on its group of nonsingular `F`-points is negation `P ↦ -P`, which sends a
nonsingular affine point `(x, y)` to `(x, -y - a₁ x - a₃)`. -/
theorem stabilizerAddEquiv_negVariableChange :
    stabilizerAddEquiv W ⟨negVariableChange W, negVariableChange_mem_stabilizer W⟩ =
      AddEquiv.neg W.toAffine.Point := by
  ext P
  rcases P with _ | ⟨x, y, h⟩
  · change stabilizerAddEquiv W _ 0 = -0
    rw [stabilizerAddEquiv_zero, neg_zero]
  · rw [stabilizerAddEquiv_some, AddEquiv.neg_apply, Affine.Point.neg_some]
    have hx : ((negVariableChange W).u : F) ^ 2 * x + (negVariableChange W).r = x := by
      simp [negVariableChange]
    have hy : ((negVariableChange W).u : F) ^ 3 * y +
        ((negVariableChange W).u : F) ^ 2 * (negVariableChange W).s * x + (negVariableChange W).t =
        W.toAffine.negY x y := by
      simp only [negVariableChange, Units.val_neg, Units.val_one, Affine.negY]
      ring
    simp only [hx, hy]

end WeierstrassCurve
