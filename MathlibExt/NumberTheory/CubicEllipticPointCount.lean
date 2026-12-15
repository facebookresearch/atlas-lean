/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Point counts of cubic elliptic curves at primes congruent to two modulo three

## References

* W. Stein, [*Elementary Number Theory: Primes, Congruences, and Secrets*](https://wstein.org/ent/ent.pdf#page=153),
  January 23, 2017, Exercise 6.4, p. 146, and answer p. 153.
-/

namespace WeierstrassCurve.Affine

private abbrev E {p : ℕ} (b : ZMod p) : Affine (ZMod p) := ⟨0, 0, 0, 0, b⟩

-- 3d = 2(p−1)+1 for d = (2p−1)/3. The same inverse exponent works at zero.
private theorem cube_inverse {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (hr : p % 3 = 2)
    (x : ZMod p) : (x ^ 3) ^ ((2 * p - 1) / 3) = x := by
  rw [← pow_mul, show 3 * ((2 * p - 1) / 3) = (p - 1) * 2 + 1 by omega]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one hx]; simp

private def yCoordinateEquiv {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (hr : p % 3 = 2)
    (b : ZMod p) : {xy : ZMod p × ZMod p // (E b).Equation xy.1 xy.2} ≃ ZMod p where
  toFun xy := xy.val.2
  invFun y := ⟨((y ^ 2 - b) ^ ((2 * p - 1) / 3), y), by
    rw [equation_iff]; dsimp [E]; simp only [zero_mul, add_zero]
    rw [← pow_mul, Nat.mul_comm _ 3, pow_mul, cube_inverse hp hr]; ring⟩
  left_inv := by
    rintro ⟨⟨x, y⟩, h⟩
    rw [equation_iff] at h
    change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + 0 * x + b at h
    simp only [zero_mul, add_zero] at h
    apply Subtype.ext; apply Prod.ext
    · change (y ^ 2 - b) ^ _ = x
      rw [h, add_sub_cancel_right, cube_inverse hp hr]
    · rfl
  right_inv _ := rfl

/-- **Point count of $y^2=x^3+b$ when $p\equiv2\pmod3$.** Over a prime field of characteristic
$p\ge5$ with $p\equiv2\pmod3$, the curve has $p+1$ points for every $b\ne0$ in that field,
including the point at infinity.

Source: W. Stein, [*Elementary Number Theory*](https://wstein.org/ent/ent.pdf#page=153),
January 23, 2017, Exercise 6.4(a,b), p. 146, and its answer on p. 153 for $b=1$.
The extension to every nonzero $b$ is derived here. -/
public theorem card_cubic_eq_prime_add_one {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (hr : p % 3 = 2)
    (b : ZMod p) (hb : b ≠ 0) :
    Nat.card (WeierstrassCurve.Affine.Point (⟨0, 0, 0, 0, b⟩ : Affine (ZMod p))) = p + 1 := by
  have hd (k : ℕ) (hk : 0 < k) (hlt : k < p) : (k : ZMod p) ≠ 0 := by
    intro h; exact (not_le_of_gt hlt) (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff ..).mp h))
  have d₂ : (2 : ZMod p) ≠ 0 := hd 2 (by decide) (by omega)
  have d₃ : (3 : ZMod p) ≠ 0 := hd 3 (by decide) (by omega)
  have disc : (E b).Δ = -(2 ^ 4 * 3 ^ 3 * b ^ 2) := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]; ring
  let : (E b).IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by
    rw [disc]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ d₂)
      (pow_ne_zero _ d₃)) (pow_ne_zero _ hb)))⟩
  change Nat.card (E b).Point = _
  rw [(E b).natCard_point_eq_natCard_affineSolutions_add_one,
    Nat.card_congr (yCoordinateEquiv hp hr b), Nat.card_zmod]

end WeierstrassCurve.Affine
