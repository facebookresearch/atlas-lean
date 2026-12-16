/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The discriminant step of the Lutz–Nagell theorem

Let $E : y^2 = x^3 + ax + b$ over $\mathbb{Q}$ with $a,b\in\mathbb{Z}$, and put
$D=4a^3+27b^2$. For $D\ne0$, Milne’s Proposition II.5.3 shows that if an affine point
$P=(x,y)$ and its double have integer coordinates, then $y=0$ or $y\mid D$.
Together with integrality of torsion points, this gives the Lutz–Nagell theorem.
The results below also apply to nonsingular points when $D=0$.

## Main statements

* `WeierstrassCurve.sq_dvd_of_two_nsmul_integral`: if $P$ has integer coordinates, $y \neq 0$ and
  $2P$ has an integer $x$-coordinate, then $y^2 \mid 4a^3 + 27b^2$.
* `WeierstrassCurve.eq_zero_or_dvd_of_two_nsmul_integral`: Milne's form, $y = 0$ or
  $y \mid 4a^3 + 27b^2$ when $P$ and $2P$ have integer coordinates.

## Implementation notes

The source proves $y \mid \Delta$. The same argument gives $y^2 \mid \Delta$: the slope
$\lambda = (3x^2 + a)/(2y)$ of the tangent at $P$ satisfies $\lambda^2 = x(2P) + 2x$, so $\lambda$
is an integer and $y \mid 3x^2 + a$; then
$(3x^2 + 4a)(3x^2 + a)^2 - 27(x^3 + ax - b)(x^3 + ax + b) = 4a^3 + 27b^2$ with
$y^2 = x^3 + ax + b$ gives $y^2 \mid 4a^3 + 27b^2$.

## References

* J. S. Milne, *Elliptic Curves*, BookSurge Publishers, 2006,
  https://www.jmilne.org/math/Books/ectext6.pdf, Chapter II, §5, Proposition 5.3 and its
  footnote, p. 65.
-/

@[expose] public section

namespace WeierstrassCurve

/-- **Lutz–Nagell: $y^2$ divides the discriminant when $P$ and $x(2P)$ are integral.** Let $W$ be
the Weierstrass curve $y^2 = x^3 + a x + b$ over $\mathbb{Q}$ with $a, b \in \mathbb{Z}$, and let
$P = (x, y)$ be a nonsingular point of $W$ with $x, y \in \mathbb{Z}$ and $y \neq 0$. If the
point $2P$ is an affine point whose $x$-coordinate is an integer, then $y^2$ divides
$4a^3 + 27b^2$.

J. S. Milne, *Elliptic Curves*, Chapter II, §5, Proposition 5.3, proves $y\mid 4a^3+27b^2$
for $y\ne0$ when $4a^3+27b^2\ne0$ and both $P$ and $2P$ have integer coordinates.
The square divisibility assuming only integrality of the doubled $x$-coordinate, and the
inclusion of nonsingular points when $4a^3+27b^2=0$, are proved here. -/
theorem sq_dvd_of_two_nsmul_integral (W : WeierstrassCurve ℚ) {a b : ℤ} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h₄ : W.a₄ = a) (h₆ : W.a₆ = b) {x y : ℤ}
    (h : W.toAffine.Nonsingular x y) (hy : y ≠ 0) {x' y' : ℚ}
    (h' : W.toAffine.Nonsingular x' y')
    (h2P : 2 • Affine.Point.some (x : ℚ) (y : ℚ) h = Affine.Point.some x' y' h')
    (hx' : ∃ m : ℤ, x' = m) :
    y ^ 2 ∣ 4 * a ^ 3 + 27 * b ^ 2 := by
  obtain ⟨m, hm⟩ := hx'
  have hyQ : (y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy
  have hne : (y : ℚ) ≠ W.toAffine.negY x y := by
    simp only [Affine.negY, h₁, h₃, zero_mul, sub_zero]
    intro hc
    exact hyQ (by linarith)
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne hne] at h2P
  have hx2 : W.toAffine.addX x x (W.toAffine.slope x x y y) = m := by
    rw [← hm]
    exact (Affine.Point.some.inj h2P).1
  set ℓ := W.toAffine.slope x x y y with hℓ
  have hℓ' : ℓ = (3 * (x : ℚ) ^ 2 + a) / (2 * y) := by
    rw [hℓ, Affine.slope_of_Y_ne rfl hne]
    simp only [Affine.negY, h₁, h₂, h₃, h₄]
    ring_nf
  have hsq : ℓ ^ 2 = ((m + 2 * x : ℤ) : ℚ) := by
    simp only [Affine.addX, h₁, h₂] at hx2
    push_cast
    linear_combination hx2
  obtain ⟨r, hr⟩ := Rat.isSquare_intCast_iff.mp ⟨ℓ, by rw [← hsq]; ring⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ℓ = k := by
    have h' : ℓ ^ 2 = (r : ℚ) ^ 2 := by rw [hsq, hr]; push_cast; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with h'' | h''
    · exact ⟨r, h''⟩
    · exact ⟨-r, by rw [h'']; push_cast; ring⟩
  have hdvd : y ∣ 3 * x ^ 2 + a := by
    refine ⟨2 * k, ?_⟩
    have : (3 * (x : ℚ) ^ 2 + a) = y * (2 * k) := by
      rw [← hk, hℓ']
      field_simp
    exact_mod_cast this
  have heq : y ^ 2 = x ^ 3 + a * x + b := by
    have := (Affine.equation_iff _ _).mp h.1
    simp only [h₁, h₂, h₃, h₄, h₆] at this
    exact_mod_cast (by linear_combination this :
      (y : ℚ) ^ 2 = (x : ℚ) ^ 3 + a * x + b)
  have hid : 4 * a ^ 3 + 27 * b ^ 2 =
      (3 * x ^ 2 + 4 * a) * (3 * x ^ 2 + a) ^ 2 -
        27 * (x ^ 3 + a * x - b) * (x ^ 3 + a * x + b) := by
    ring
  rw [hid, ← heq]
  exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdvd 2) _) (dvd_mul_left _ _)

/-- **Lutz–Nagell: $y = 0$ or $y$ divides the discriminant when $P$ and $2P$ are integral.** Let
$W$ be the Weierstrass curve $y^2 = x^3 + a x + b$ over $\mathbb{Q}$ with $a, b \in \mathbb{Z}$,
and let $P = (x, y)$ be a nonsingular point of $W$ with $x, y \in \mathbb{Z}$. Suppose that $2P$
has integer coordinates: whenever $2P$ is an affine point $(x', y')$, both $x'$ and $y'$ are
integers. Then $y = 0$ or $y$ divides $4a^3 + 27b^2$.

Source for $4a^3+27b^2\ne0$: J. S. Milne, *Elliptic Curves*, Chapter II, §5,
Proposition 5.3, p. 65. The statement here also includes $4a^3+27b^2=0$. -/
theorem eq_zero_or_dvd_of_two_nsmul_integral (W : WeierstrassCurve ℚ) {a b : ℤ}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h₄ : W.a₄ = a) (h₆ : W.a₆ = b) {x y : ℤ}
    (h : W.toAffine.Nonsingular x y)
    (h2P : ∀ (x' y' : ℚ) (h' : W.toAffine.Nonsingular x' y'),
      2 • Affine.Point.some (x : ℚ) (y : ℚ) h = Affine.Point.some x' y' h' →
        ∃ m n : ℤ, x' = m ∧ y' = n) :
    y = 0 ∨ y ∣ 4 * a ^ 3 + 27 * b ^ 2 := by
  by_cases hy : y = 0
  · exact Or.inl hy
  right
  have hne : (y : ℚ) ≠ W.toAffine.negY x y := by
    simp only [Affine.negY, h₁, h₃, zero_mul, sub_zero]
    intro hc
    exact hy (by exact_mod_cast (by linarith : (y : ℚ) = 0))
  have hP := Affine.Point.add_self_of_Y_ne (h₁ := h) hne
  rw [← two_nsmul] at hP
  obtain ⟨m, -, hm, -⟩ := h2P _ _ _ hP
  exact (dvd_pow_self y two_ne_zero).trans
    (sq_dvd_of_two_nsmul_integral W h₁ h₂ h₃ h₄ h₆ h hy _ hP ⟨m, hm⟩)

end WeierstrassCurve
