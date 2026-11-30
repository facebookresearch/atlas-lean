/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PoleOrderAtInfinity

/-!
# Functions with a pole of order at most three at infinity, in one statement

`WeierstrassCurve.valuationAtInfinity_coordinateRing_spec` collects the decomposition
`f = p(x) + q(x) y` of the affine coordinate ring of a Weierstrass curve over a field and the
valuation at the point at infinity of such `f`, from
`WeierstrassCurve.existsUnique_eq_add_mul_affineY` and the `WeierstrassCurve.valuationAtInfinity_*`
lemmas on the pole order at infinity.
-/

@[expose] public section

open Polynomial

namespace WeierstrassCurve

variable {F : Type*} [Field F] (W : WeierstrassCurve F)

open scoped Classical in
/-- **Functions with a pole of order at most three at infinity.** Let `W` be a Weierstrass curve
over a field `F`, with affine coordinate ring `A_W`, and `v_O = exp (-ord_O)` the valuation at the
point at infinity `O` (`WeierstrassCurve.valuationAtInfinity`).
* Every `f ∈ A_W` is `p(x) + q(x) y` for unique `p, q ∈ F[x]`.
* `v_O (p(x) + q(x) y) = max (exp (2 deg p)) (exp (2 deg q + 3))`, a term being `0` when its
  polynomial is `0`; that is, `ord_O f = -max (2 deg p, 2 deg q + 3)` for `f ≠ 0`.
* `ord_O f ≥ -2` exactly for `f ∈ F + F x`, and `ord_O f ≥ -3` exactly for `f ∈ F + F x + F y`.
* `ord_O (r + u x) = -2` exactly when `u ≠ 0`, and `ord_O (t + s x + u y) = -3` exactly when
  `u ≠ 0`.

The source assumes `Δ_W ≠ 0`; it is not needed.

Source: J. S. Milne, *Elliptic Curves*, second edition, World Scientific, 2021, author's version
<https://jmilne.org/math/Books/EC2.pdf>, Chapter II, §1, p. 47 (the bases `{1, x}` and `{1, x, y}`
of `L(2[O])` and `L(3[O])`), and proof of Theorem 2.1(b), p. 50. -/
theorem valuationAtInfinity_coordinateRing_spec :
    (∀ f : W.toAffine.CoordinateRing, ∃! pq : F[X] × F[X],
      AdjoinRoot.of W.toAffine.polynomial pq.1 +
        AdjoinRoot.of W.toAffine.polynomial pq.2 * W.affineY = f) ∧
    (∀ p q : F[X], W.valuationAtInfinity (algebraMap (AdjoinRoot W.toAffine.polynomial)
        W.toAffine.FunctionField (AdjoinRoot.of W.toAffine.polynomial p +
          AdjoinRoot.of W.toAffine.polynomial q * W.affineY)) =
      max (if p = 0 then 0 else WithZero.exp (2 * (p.natDegree : ℤ)))
        (if q = 0 then 0 else WithZero.exp (2 * (q.natDegree : ℤ) + 3))) ∧
    (∀ f : W.toAffine.CoordinateRing,
      W.valuationAtInfinity (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField f) ≤
          WithZero.exp 2 ↔
        ∃ r u : F, f = algebraMap F W.toAffine.CoordinateRing r +
          algebraMap F W.toAffine.CoordinateRing u * W.affineX) ∧
    (∀ f : W.toAffine.CoordinateRing,
      W.valuationAtInfinity (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField f) ≤
          WithZero.exp 3 ↔
        ∃ t s u : F, f = algebraMap F W.toAffine.CoordinateRing t +
          algebraMap F W.toAffine.CoordinateRing s * W.affineX +
            algebraMap F W.toAffine.CoordinateRing u * W.affineY) ∧
    (∀ r u : F, W.valuationAtInfinity
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (algebraMap F W.toAffine.CoordinateRing r +
          algebraMap F W.toAffine.CoordinateRing u * W.affineX)) = WithZero.exp 2 ↔ u ≠ 0) ∧
    (∀ t s u : F, W.valuationAtInfinity
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (algebraMap F W.toAffine.CoordinateRing t +
          algebraMap F W.toAffine.CoordinateRing s * W.affineX +
            algebraMap F W.toAffine.CoordinateRing u * W.affineY)) = WithZero.exp 3 ↔ u ≠ 0) :=
  ⟨W.existsUnique_eq_add_mul_affineY, W.valuationAtInfinity_add_mul_affineY,
    W.valuationAtInfinity_le_exp_two_iff, W.valuationAtInfinity_le_exp_three_iff,
    W.valuationAtInfinity_add_mul_affineX_eq_exp_two_iff,
    W.valuationAtInfinity_add_mul_affineX_add_mul_affineY_eq_exp_three_iff⟩

end WeierstrassCurve
