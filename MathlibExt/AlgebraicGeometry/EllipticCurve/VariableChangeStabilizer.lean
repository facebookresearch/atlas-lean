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

* `WeierstrassCurve.stabilizerAddEquiv`: each `C` in the stabilizer acts on the points of `W` as
  an additive automorphism, fixing the point at infinity and sending an affine point `(x, y)` to
  `(u² x + r, u³ y + u² s x + t)` (`WeierstrassCurve.stabilizerAddEquiv_some`); it is the additive
  equivalence `WeierstrassCurve.Affine.Point.variableChangeAddEquiv` of `C • W = W` with `W`,
  composed with `WeierstrassCurve.pointAddEquivOfEq`;
* `WeierstrassCurve.negVariableChange`: the variable change `C₋ = (-1, 0, -a₁, -a₃)` lies in the
  stabilizer (`WeierstrassCurve.negVariableChange_mem_stabilizer`), and it acts on the points of
  `W` as negation (`WeierstrassCurve.stabilizerAddEquiv_negVariableChange`).

So the variable changes fixing `W` act on its group of points by automorphisms, and this action
contains `[-1]`. That every automorphism of an elliptic curve fixing the origin arises this way is
not proved here.

## References

* J. S. Milne, *Elliptic Curves*, second edition, World Scientific, 2021; author's version
  <https://jmilne.org/math/Books/EC2.pdf>, Chapter II, Theorem 2.4(b), pp. 52–53 (the
  transformation formulas for `u, r, s, t`).
* S. D. Galbraith, *Mathematics of Public Key Cryptography*, version 2.0, Chapter 9,
  <https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf>, Example 9.4.2 (`P ↦ -P` is an
  automorphism that is not the identity map).
-/

@[expose] public section

namespace WeierstrassCurve

variable {F : Type*} [Field F]

open VariableChange

variable (W : WeierstrassCurve F) [DecidableEq F]

/-- **A variable change fixing a Weierstrass curve acts on its points.** For a Weierstrass curve
`W` over a field `F` and a variable change `C = (u, r, s, t)` in the stabilizer of `W`, that is,
with `C • W = W`, the additive automorphism of the points of `W` that fixes the point at infinity
and sends an affine point `(x, y)` to `(u² x + r, u³ y + u² s x + t)`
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

/-- The variable change `C₋ = (-1, 0, -a₁, -a₃)` of a Weierstrass curve
`y² + a₁ x y + a₃ y = x³ + a₂ x² + a₄ x + a₆`. -/
def negVariableChange : VariableChange F :=
  ⟨-1, 0, -W.a₁, -W.a₃⟩

omit [DecidableEq F] in
/-- `C₋ = (-1, 0, -a₁, -a₃)` fixes `W`. -/
theorem negVariableChange_smul : negVariableChange W • W = W := by
  have hu : ((negVariableChange W).u⁻¹ : Fˣ) = -1 := by simp [negVariableChange]
  ext
  · rw [variableChange_a₁, hu]; simp [negVariableChange]; ring
  · rw [variableChange_a₂, hu]; simp [negVariableChange]; ring
  · rw [variableChange_a₃, hu]; simp [negVariableChange]; ring
  · rw [variableChange_a₄, hu]; simp [negVariableChange]; ring
  · rw [variableChange_a₆, hu]; simp [negVariableChange]; ring

omit [DecidableEq F] in
/-- `C₋ = (-1, 0, -a₁, -a₃)` lies in the stabilizer of `W`. -/
theorem negVariableChange_mem_stabilizer :
    negVariableChange W ∈ MulAction.stabilizer (VariableChange F) W :=
  MulAction.mem_stabilizer_iff.mpr (negVariableChange_smul W)

/-- **Variable changes fixing a Weierstrass curve.** Let `W : y² + a₁ x y + a₃ y = x³ + a₂ x² + a₄ x
+ a₆` be a Weierstrass curve over a field `F`. The variable changes `C = (u, r, s, t)` with
`C • W = W` form the stabilizer subgroup `MulAction.stabilizer (VariableChange F) W` of the group
of variable changes; each of its elements acts on the points of `W` as an additive automorphism
fixing the point at infinity and sending an affine point `(x, y)` to `(u² x + r, u³ y + u² s x + t)`
(`WeierstrassCurve.stabilizerAddEquiv`, `WeierstrassCurve.stabilizerAddEquiv_some`). The variable
change `C₋ = (-1, 0, -a₁, -a₃)` lies in the stabilizer and acts on the points as negation
`P ↦ -P`, which sends `(x, y)` to `(x, -y - a₁ x - a₃)`. -/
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
