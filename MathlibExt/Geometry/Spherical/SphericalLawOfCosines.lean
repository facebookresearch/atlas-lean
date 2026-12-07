/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace MetaMathlibExt

@[expose] public section

open scoped BigOperators

/-- Write $x \cdot y = \sum_{i=1}^{3} x_i y_i$ and $\lVert y \rVert = \sqrt{y \cdot y}$ on
$\mathbb{R}^3$. For unit vectors $x, w \in \mathbb{R}^3$ and a real $\theta$ with $0 < \theta < \pi$
and $x \cdot w = \cos \theta$, the component of $x$ orthogonal to $w$ has norm $\sin \theta$:
$\lVert x - (x \cdot w)\, w \rVert = \sin \theta$. -/
private lemma sqrt_sum_sq_sub_proj_eq_sin (θ : ℝ) (x w : Fin 3 → ℝ)
    (hθ : 0 < θ ∧ θ < Real.pi)
    (hx : ∑ i, x i * x i = 1)
    (hw : ∑ i, w i * w i = 1)
    (hxw : ∑ i, x i * w i = Real.cos θ) :
    Real.sqrt (∑ i, (x i - (∑ j, x j * w j) * w i) * (x i - (∑ j, x j * w j) * w i))
      = Real.sin θ := by
  have hsum : (∑ i : Fin 3, (x i - (∑ j, x j * w j) * w i) * (x i - (∑ j, x j * w j) * w i))
      = (∑ i : Fin 3, x i * x i) - (2 * (∑ j, x j * w j)) * (∑ i : Fin 3, x i * w i)
        + (∑ j, x j * w j) ^ 2 * (∑ i : Fin 3, w i * w i) := by
    calc ∑ i : Fin 3, (x i - (∑ j, x j * w j) * w i) * (x i - (∑ j, x j * w j) * w i)
        = ∑ i : Fin 3, ((x i * x i) - (2 * (∑ j, x j * w j)) * (x i * w i)
          + (∑ j, x j * w j) ^ 2 * (w i * w i)) :=
            Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i : Fin 3, x i * x i) - (2 * (∑ j, x j * w j)) * (∑ i : Fin 3, x i * w i)
          + (∑ j, x j * w j) ^ 2 * (∑ i : Fin 3, w i * w i) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsq : (∑ i, (x i - (∑ j, x j * w j) * w i) * (x i - (∑ j, x j * w j) * w i))
      = Real.sin θ ^ 2 := by
    rw [hsum, hx, hw, hxw, Real.sin_sq]
    ring
  rw [hsq, Real.sqrt_sq (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le]

/-- **Spherical law of cosines, general form.** Write $x \cdot y = \sum_{i=1}^{3} x_i y_i$ for the
dot product and $\lVert x \rVert = \sqrt{x \cdot x}$ for the Euclidean norm on $\mathbb{R}^3$. Let
$u, v, w \in \mathbb{R}^3$ be unit vectors and let $a, b, c, C$ be real numbers with $0 < a < \pi$
and $0 < b < \pi$. Suppose that $v \cdot w = \cos a$, $u \cdot w = \cos b$, $u \cdot v = \cos c$
and
$$
\cos C = \frac{u \cdot v - (u \cdot w)(v \cdot w)}
{\lVert u - (u \cdot w)\, w \rVert \, \lVert v - (v \cdot w)\, w \rVert}.
$$
Then $\cos c = \cos a \cos b + \sin a \sin b \cos C$.

Only $a$ and $b$ need to lie in $(0, \pi)$: $c$ and $C$ enter only through their cosines. The
quotient above is the cosine of the angle at $w$ between the great-circle arcs from $w$ to $u$
and from $w$ to $v$. -/
theorem spherical_law_of_cosines_general (a b c C : ℝ)
    (u v w : Fin 3 → ℝ)
    (ha : 0 < a ∧ a < Real.pi)
    (hb : 0 < b ∧ b < Real.pi)
    (hu : ∑ i, u i * u i = 1)
    (hv : ∑ i, v i * v i = 1)
    (hw : ∑ i, w i * w i = 1)
    (ha_side : ∑ i, v i * w i = Real.cos a)
    (hb_side : ∑ i, u i * w i = Real.cos b)
    (hc_side : ∑ i, u i * v i = Real.cos c)
    (hC_angle : Real.cos C = ((∑ i, u i * v i) - (∑ i, u i * w i) * (∑ i, v i * w i)) /
      (Real.sqrt (∑ i, (u i - (∑ j, u j * w j) * w i) * (u i - (∑ j, u j * w j) * w i)) * Real.sqrt
      (∑ i, (v i - (∑ j, v j * w j) * w i) * (v i - (∑ j, v j * w j) * w i)))) :
    Real.cos c = Real.cos a * Real.cos b + Real.sin a * Real.sin b * Real.cos C := by
  have hsin_a_pos : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have hsin_b_pos : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2
  have hsin_a_ne : Real.sin a ≠ 0 := ne_of_gt hsin_a_pos
  have hsin_b_ne : Real.sin b ≠ 0 := ne_of_gt hsin_b_pos
  rw [sqrt_sum_sq_sub_proj_eq_sin b u w hb hu hw hb_side,
    sqrt_sum_sq_sub_proj_eq_sin a v w ha hv hw ha_side, hc_side, hb_side, ha_side] at hC_angle
  have hdenom_ne : Real.sin b * Real.sin a ≠ 0 := mul_ne_zero hsin_b_ne hsin_a_ne
  have hmul : Real.cos C * (Real.sin b * Real.sin a) = Real.cos c - Real.cos b * Real.cos a := by
    rw [hC_angle]
    field_simp
  linear_combination -hmul

set_option linter.unusedVariables false in
/-- **Spherical law of cosines.** Write $x \cdot y = \sum_{i=1}^{3} x_i y_i$ for the dot product
and $\lVert x \rVert = \sqrt{x \cdot x}$ for the Euclidean norm on $\mathbb{R}^3$. Let
$u, v, w \in \mathbb{R}^3$ be unit vectors and let $a, b, c, C$ be real numbers, each strictly
between $0$ and $\pi$. Suppose that $v \cdot w = \cos a$, $u \cdot w = \cos b$,
$u \cdot v = \cos c$ and
$$
\cos C = \frac{u \cdot v - (u \cdot w)(v \cdot w)}
{\lVert u - (u \cdot w)\, w \rVert \, \lVert v - (v \cdot w)\, w \rVert}.
$$
Then $\cos c = \cos a \cos b + \sin a \sin b \cos C$.

Geometrically, $u$, $v$, $w$ are the vertices of a spherical triangle on the unit sphere, $a$,
$b$, $c$ are the lengths of the sides opposite $u$, $v$, $w$, and $C$ is the angle at $w$,
opposite the side $c$.

Source: https://en.wikipedia.org/wiki/Spherical_law_of_cosines
(statement `spherical-cosines-s1`).
It follows from `spherical_law_of_cosines_general`; the hypotheses `hc` and `hC` are unused
and keep the source's shape.
Proves `Wanted` entry `spherical_law_of_cosines`.
-/
theorem spherical_law_of_cosines (a b c C : ℝ)
    (u v w : Fin 3 → ℝ)
    (ha : 0 < a ∧ a < Real.pi)
    (hb : 0 < b ∧ b < Real.pi)
    (hc : 0 < c ∧ c < Real.pi)
    (hC : 0 < C ∧ C < Real.pi)
    (hu : ∑ i, u i * u i = 1)
    (hv : ∑ i, v i * v i = 1)
    (hw : ∑ i, w i * w i = 1)
    (ha_side : ∑ i, v i * w i = Real.cos a)
    (hb_side : ∑ i, u i * w i = Real.cos b)
    (hc_side : ∑ i, u i * v i = Real.cos c)
    (hC_angle : Real.cos C = ((∑ i, u i * v i) - (∑ i, u i * w i) * (∑ i, v i * w i)) /
      (Real.sqrt (∑ i, (u i - (∑ j, u j * w j) * w i) * (u i - (∑ j, u j * w j) * w i)) * Real.sqrt
      (∑ i, (v i - (∑ j, v j * w j) * w i) * (v i - (∑ j, v j * w j) * w i)))) :
    Real.cos c = Real.cos a * Real.cos b + Real.sin a * Real.sin b * Real.cos C := by
  exact spherical_law_of_cosines_general a b c C u v w ha hb hu hv hw ha_side hb_side hc_side
    hC_angle

end

end MetaMathlibExt
