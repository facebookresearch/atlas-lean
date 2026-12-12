/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Tactic.Ring

/-!
# The Tate normal form

## References

* Andrew V. Sutherland, [*Constructing elliptic curves over finite fields with prescribed torsion*](https://arxiv.org/pdf/0811.0296), v4, eq. (1), p. 1, and §2, eq. (3), p. 3.
-/

namespace WeierstrassCurve

/-- **Tate normal form.** For elements $b,c$ of a commutative ring, the Weierstrass equation is
$y^2+(1-c)xy-by=x^3-bx^2$.

Source: Andrew V. Sutherland, [*Constructing elliptic curves over finite fields with prescribed torsion*](https://arxiv.org/pdf/0811.0296),
v4, equation (1), p. 1 (in the nonsingular example over a finite field, the distinguished point is
$(0,0)$); Sutherland works over fields, and the version here for commutative rings is defined
here. -/
@[expose] public def tateNormalForm {R : Type*} [CommRing R] (b c : R) : WeierstrassCurve R :=
  ⟨1 - c, -b, -b, 0, 0⟩

/-- **Discriminant of the Tate normal form.** For elements $b,c$ of a commutative ring,
the Tate normal form has discriminant $b^3(16b^2-8bc^2-20bc+b+c(c-1)^3)$.

Source: Andrew V. Sutherland, [*Constructing elliptic curves over finite fields with prescribed torsion*](https://arxiv.org/pdf/0811.0296),
v4, §2, equation (3), p. 3; Sutherland works over fields, and the version here for commutative
rings is proved here. -/
public theorem tateNormalForm_Δ {R : Type*} [CommRing R] (b c : R) :
    (tateNormalForm b c).Δ = b ^ 3 * (16 * b ^ 2 - 8 * b * c ^ 2 - 20 * b * c + b +
      c * (c - 1) ^ 3) := by
  simp [tateNormalForm, Δ, b₂, b₄, b₆, b₈]; ring

/-- **$j$-invariant of the Tate normal form.** For nonsingular parameters over a field, $j$ is
$(((1-c)^2-4b)^2+24b(1-c))^3$ divided by $b^3(16b^2-8bc^2-20bc+b+c(c-1)^3)$.

Source: Andrew V. Sutherland, [*Constructing elliptic curves over finite fields with prescribed torsion*](https://arxiv.org/pdf/0811.0296),
v4, equations (1) and (3), pp. 1, 3; the displayed expression for $j$ is derived here from
$j=c_4^3/\Delta$. -/
public theorem tateNormalForm_j {K : Type*} [Field K] (b c : K) [(tateNormalForm b c).IsElliptic] :
    (tateNormalForm b c).j = (((1 - c) ^ 2 - 4 * b) ^ 2 + 24 * b * (1 - c)) ^ 3 /
      (b ^ 3 * (16 * b ^ 2 - 8 * b * c ^ 2 - 20 * b * c + b + c * (c - 1) ^ 3)) := by
  have h : (tateNormalForm b c).c₄ = ((1 - c) ^ 2 - 4 * b) ^ 2 + 24 * b * (1 - c) := by
    simp [tateNormalForm, c₄, b₂, b₄]; ring
  rw [j_eq, tateNormalForm_Δ, h, div_eq_inv_mul]

end WeierstrassCurve
