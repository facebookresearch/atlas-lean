/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A Vélu map for a pair of opposite flexes

## References

* A. Sutherland, *18.783 Elliptic Curves*, Fall 2025, Lecture 5, Theorem 5.15.
-/

namespace WeierstrassCurve

/-- **Affine image of the three-isogeny at a flex.** Let $K$ be a field of characteristic different
from two and three. On $E:y^2=x^3+Ax+B$ with $4A^3+27B^2\ne0$ over $K$, take a point $Q=(r,s)$ with
$s\ne0$ whose tangent slope $m$, given by $2sm=3r^2+A$, satisfies $m^2=3r$, so it is a flex. Set
$t=3r^2+A$, $A'=A-10t$, $B'=B-14(2s^2+tr)$. For a point $(x,y)$ on $E$ with $u=x-r\ne0$, set
$X=x+2t/u+4s^2/u^2$ and $Y=y(1-2t/u^2-8s^2/u^3)$. Then $4A'^3+27B'^2\ne0$ and $Y^2=X^3+A'X+B'$.
The hypothesis $2\ne0$ is the source's standing assumption for curves $y^2=f(x)$; the identity
itself does not need it.

Source: A. Sutherland,
[*18.783 Elliptic Curves*, Lecture 5](https://math.mit.edu/classes/18.783/2025/LectureNotes5.pdf),
Fall 2025, Theorem 5.15 and Remark 5.16, pp. 7–8. This is Theorem 5.15 for the subgroup
$\{0,Q,-Q\}$ of order three, summed over one point of each pair $\pm Q$ and doubled as in
Remark 5.16; the description of $Q$ as a flex and the direct algebraic verification are derived
here. -/
public theorem velu_three_affine_image {K : Type*} [Field K] {A B r s m x y : K}
    (_h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hs : s ≠ 0) (hm : 2 * s * m = 3 * r ^ 2 + A)
    (hf : m ^ 2 = 3 * r) (hQ : s ^ 2 = r ^ 3 + A * r + B) (hE : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hP : y ^ 2 = x ^ 3 + A * x + B) (hx : x ≠ r) :
    let t := 3 * r ^ 2 + A
    let u := x - r
    let A' := A - 10 * t
    let B' := B - 14 * (2 * s ^ 2 + t * r)
    let X := x + 2 * t / u + 4 * s ^ 2 / u ^ 2
    let Y := y * (1 - 2 * t / u ^ 2 - 8 * s ^ 2 / u ^ 3)
    4 * A' ^ 3 + 27 * B' ^ 2 ≠ 0 ∧ Y ^ 2 = X ^ 3 + A' * X + B' := by
  obtain ⟨v, rfl⟩ : ∃ v : K, x = v+r := ⟨x-r, by ring⟩
  have hv : v ≠ 0 := fun e => hx (by simp [e])
  obtain rfl : B = s^2 - (r^3+A*r) := by linear_combination -hQ
  obtain rfl : A = 2*s*m-3*r^2 := by linear_combination -hm
  obtain rfl : r = m^2/3 := (eq_div_iff h3).mpr (by linear_combination -hf)
  dsimp only; constructor
  · have fac : 4*(2*s*m-3*(m^2/3)^2)^3 + 27*(s^2-((m^2/3)^3+(2*s*m-3*(m^2/3)^2)*(m^2/3)))^2 =
        s^3 * (27*s-4*m^3) := by field_simp [h3]; ring
    rw [fac] at hE
    convert mul_ne_zero hs (pow_ne_zero 3 (mul_ne_zero_iff.mp hE).2) using 1
    field_simp [h3]; ring
  · simp only [add_sub_cancel_right, mul_pow, hP]; field_simp [hv, h3]; ring

end WeierstrassCurve
