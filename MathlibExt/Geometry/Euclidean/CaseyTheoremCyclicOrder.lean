/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

private theorem dist_sq_of_angles {O c1 c2 : EuclideanSpace ℝ (Fin 2)} {θ1 θ2 : ℝ}
    (hc1 : c1 - O = dist c1 O • !₂[Real.cos θ1, Real.sin θ1])
    (hc2 : c2 - O = dist c2 O • !₂[Real.cos θ2, Real.sin θ2]) :
    dist c1 c2 ^ 2 = dist c1 O ^ 2 + dist c2 O ^ 2
      - 2 * dist c1 O * dist c2 O * Real.cos (θ2 - θ1) := by
  have hsub : c2 - c1 = dist c2 O • !₂[Real.cos θ2, Real.sin θ2]
      - dist c1 O • !₂[Real.cos θ1, Real.sin θ1] := by
    have h : c2 - c1 = (c2 - O) - (c1 - O) := by abel
    rw [h, hc2, hc1]
  have hnorm : ‖(dist c2 O • !₂[Real.cos θ2, Real.sin θ2]
      - dist c1 O • !₂[Real.cos θ1, Real.sin θ1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2
      = (dist c2 O * Real.cos θ2 - dist c1 O * Real.cos θ1) ^ 2
      + (dist c2 O * Real.sin θ2 - dist c1 O * Real.sin θ1) ^ 2 := by
    rw [EuclideanSpace.norm_eq]
    rw [Real.sq_sqrt (by positivity)]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [dist_comm c1 c2, dist_eq_norm, hsub, hnorm]
  have hcos : Real.cos θ1 * Real.cos θ2 + Real.sin θ1 * Real.sin θ2
      = Real.cos (θ2 - θ1) := by
    rw [Real.cos_sub]; ring
  have h1 : Real.cos θ1 ^ 2 + Real.sin θ1 ^ 2 = 1 := Real.cos_sq_add_sin_sq θ1
  have h2 : Real.cos θ2 ^ 2 + Real.sin θ2 ^ 2 = 1 := Real.cos_sq_add_sin_sq θ2
  linear_combination dist c2 O ^ 2 * h2 + dist c1 O ^ 2 * h1
    - 2 * dist c1 O * dist c2 O * hcos

private theorem tangent_eq_of_dist {R D t d1 d2 r1 r2 Δ : ℝ}
    (hd1pos : 0 < d1) (hd2pos : 0 < d2)
    (he1 : d1 = R - r1) (he2 : d2 = R - r2)
    (hD : D ^ 2 = d1 ^ 2 + d2 ^ 2 - 2 * d1 * d2 * Real.cos Δ)
    (ht : t ^ 2 = D ^ 2 - (r1 - r2) ^ 2)
    (htpos : 0 < t)
    (hΔ1 : 0 < Δ) (hΔ2 : Δ < 2 * Real.pi) :
    t = 2 * √((R - r1) * (R - r2)) * Real.sin (Δ / 2) := by
  have hA1 : (0:ℝ) < R - r1 := by rw [← he1]; exact hd1pos
  have hA2 : (0:ℝ) < R - r2 := by rw [← he2]; exact hd2pos
  have hsin : (0:ℝ) < Real.sin (Δ / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · linarith
    · have hpi := Real.pi_pos; linarith
  have hS : (√((R - r1) * (R - r2))) ^ 2 = (R - r1) * (R - r2) :=
    Real.sq_sqrt (le_of_lt (mul_pos hA1 hA2))
  have hsin2 : Real.sin (Δ / 2) ^ 2 = 1 / 2 - Real.cos Δ / 2 := by
    have h := Real.sin_sq_eq_half_sub (Δ / 2)
    have h2 : (2:ℝ) * (Δ / 2) = Δ := by ring
    rw [h2] at h
    exact h
  have hSring : (R - r1) ^ 2 + (R - r2) ^ 2 - (r1 - r2) ^ 2
      = 2 * ((R - r1) * (R - r2)) := by ring
  have hsq : t ^ 2 = (2 * √((R - r1) * (R - r2)) * Real.sin (Δ / 2)) ^ 2 := by
    rw [ht, hD, he1, he2]
    linear_combination -4 * (Real.sin (Δ / 2)) ^ 2 * hS
      - 4 * ((R - r1) * (R - r2)) * hsin2 + hSring
  have hRHSpos : (0:ℝ) < 2 * √((R - r1) * (R - r2)) * Real.sin (Δ / 2) := by
    have hSpos : (0:ℝ) < √((R - r1) * (R - r2)) :=
      Real.sqrt_pos.mpr (mul_pos hA1 hA2)
    have h2 : (0:ℝ) < 2 * √((R - r1) * (R - r2)) := by linarith
    linarith [mul_pos h2 hsin]
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq) with h | h
  · exact h
  · linarith

private theorem trig_aux {a b c : ℝ} :
    Real.sin (a / 2) * Real.sin (c / 2)
      + Real.sin (b / 2) * Real.sin ((a + b + c) / 2)
    = Real.sin ((a + b) / 2) * Real.sin ((b + c) / 2) := by
  have p1 := Real.two_mul_sin_mul_sin (a / 2) (c / 2)
  have p2 := Real.two_mul_sin_mul_sin (b / 2) ((a + b + c) / 2)
  have p3 := Real.two_mul_sin_mul_sin ((a + b) / 2) ((b + c) / 2)
  have e1 : a / 2 - c / 2 = (a + b) / 2 - (b + c) / 2 := by ring
  have e2 : b / 2 - (a + b + c) / 2 = -(a / 2 + c / 2) := by ring
  have e3 : b / 2 + (a + b + c) / 2 = (a + b) / 2 + (b + c) / 2 := by ring
  rw [e1] at p1
  rw [e2, Real.cos_neg] at p2
  rw [e3] at p2
  linear_combination (p1 + p2 - p3) / 2

/-- Let `O, c₁, c₂` be points of the Euclidean plane, and write `d` for Euclidean distance.
Suppose `c_i - O = d(c_i, O)(cos θ_i, sin θ_i)`, where `r_i < R` and
`d(c_i, O) + r_i = R` for `i = 1, 2`, and `θ₁ < θ₂ < θ₁ + 2π`. If `t > 0` satisfies
`t² = d(c₁, c₂)² - (r₁ - r₂)²`, then `t = 2 √(R - r₁) √(R - r₂) sin((θ₂ - θ₁) / 2)`. -/
private theorem tangent_of_angles {O c1 c2 : EuclideanSpace ℝ (Fin 2)} {R r1 r2 t θ1 θ2 : ℝ}
    (hlt1 : r1 < R) (hlt2 : r2 < R)
    (hinner1 : dist c1 O + r1 = R) (hinner2 : dist c2 O + r2 = R)
    (hc1 : c1 - O = dist c1 O • !₂[Real.cos θ1, Real.sin θ1])
    (hc2 : c2 - O = dist c2 O • !₂[Real.cos θ2, Real.sin θ2])
    (hθ12 : θ1 < θ2) (hθ21 : θ2 < θ1 + 2 * Real.pi)
    (ht : t ^ 2 = dist c1 c2 ^ 2 - (r1 - r2) ^ 2) (htpos : 0 < t) :
    t = 2 * √(R - r1) * √(R - r2) * Real.sin ((θ2 - θ1) / 2) := by
  have hT : t = 2 * √((R - r1) * (R - r2)) * Real.sin ((θ2 - θ1) / 2) :=
    tangent_eq_of_dist (by linarith) (by linarith) (by linarith) (by linarith)
      (dist_sq_of_angles hc1 hc2) ht htpos (by linarith) (by linarith)
  rw [hT, Real.sqrt_mul (sub_nonneg.2 hlt1.le)]
  ring

/-- **Core identity behind Casey's theorem in cyclic order.** In the Euclidean plane, write
$d(p, q)$ for the distance between points $p$ and $q$. Let $O, c_1, c_2, c_3, c_4$ be points and
$R, r_1, r_2, r_3, r_4$ real numbers with $r_i < R$ and $d(c_i, O) + r_i = R$ for each $i$.
Suppose $c_i - O = d(c_i, O)(\cos\theta_i, \sin\theta_i)$ for real numbers
$\theta_1 < \theta_2 < \theta_3 < \theta_4 < \theta_1 + 2\pi$. For each pair $(i, j)$ among
$(1, 2), (2, 3), (3, 4), (4, 1), (1, 3), (2, 4)$ let $t_{ij} > 0$ satisfy
$t_{ij}^2 = d(c_i, c_j)^2 - (r_i - r_j)^2$. Then $t_{12} t_{34} + t_{23} t_{41} = t_{13} t_{24}$.

Compared with Casey's theorem for four circles in arbitrary cyclic order, neither $R$ nor the
$r_i$ need be positive and the circles need not be pairwise disjoint. -/
theorem casey_theorem_cyclic_order_core {O c1 c2 c3 c4 : EuclideanSpace ℝ (Fin 2)}
    {R r1 r2 r3 r4 t12 t23 t34 t41 t13 t24 θ1 θ2 θ3 θ4 : ℝ}
    (hlt1 : r1 < R) (hlt2 : r2 < R) (hlt3 : r3 < R) (hlt4 : r4 < R)
    (hinner1 : dist c1 O + r1 = R)
    (hinner2 : dist c2 O + r2 = R)
    (hinner3 : dist c3 O + r3 = R)
    (hinner4 : dist c4 O + r4 = R)
    (ht12 : t12 ^ 2 = dist c1 c2 ^ 2 - (r1 - r2) ^ 2)
    (ht23 : t23 ^ 2 = dist c2 c3 ^ 2 - (r2 - r3) ^ 2)
    (ht34 : t34 ^ 2 = dist c3 c4 ^ 2 - (r3 - r4) ^ 2)
    (ht41 : t41 ^ 2 = dist c4 c1 ^ 2 - (r4 - r1) ^ 2)
    (ht13 : t13 ^ 2 = dist c1 c3 ^ 2 - (r1 - r3) ^ 2)
    (ht24 : t24 ^ 2 = dist c2 c4 ^ 2 - (r2 - r4) ^ 2)
    (ht12pos : 0 < t12) (ht23pos : 0 < t23) (ht34pos : 0 < t34)
    (ht41pos : 0 < t41) (ht13pos : 0 < t13) (ht24pos : 0 < t24)
    (hθ12 : θ1 < θ2) (hθ23 : θ2 < θ3) (hθ34 : θ3 < θ4) (hθ41 : θ4 < θ1 + 2 * Real.pi)
    (hc1 : c1 - O = dist c1 O • !₂[Real.cos θ1, Real.sin θ1])
    (hc2 : c2 - O = dist c2 O • !₂[Real.cos θ2, Real.sin θ2])
    (hc3 : c3 - O = dist c3 O • !₂[Real.cos θ3, Real.sin θ3])
    (hc4 : c4 - O = dist c4 O • !₂[Real.cos θ4, Real.sin θ4])
    : t12 * t34 + t23 * t41 = t13 * t24 := by
  have T12 := tangent_of_angles hlt1 hlt2 hinner1 hinner2 hc1 hc2 hθ12 (by linarith) ht12 ht12pos
  have T23 := tangent_of_angles hlt2 hlt3 hinner2 hinner3 hc2 hc3 hθ23 (by linarith) ht23 ht23pos
  have T34 := tangent_of_angles hlt3 hlt4 hinner3 hinner4 hc3 hc4 hθ34 (by linarith) ht34 ht34pos
  have T13 := tangent_of_angles hlt1 hlt3 hinner1 hinner3 hc1 hc3 (by linarith) (by linarith)
    ht13 ht13pos
  have T24 := tangent_of_angles hlt2 hlt4 hinner2 hinner4 hc2 hc4 (by linarith) (by linarith)
    ht24 ht24pos
  have ht14 : t41 ^ 2 = dist c1 c4 ^ 2 - (r1 - r4) ^ 2 := by
    rw [ht41, dist_comm c4 c1]
    ring
  have T41 := tangent_of_angles hlt1 hlt4 hinner1 hinner4 hc1 hc4 (by linarith) hθ41
    ht14 ht41pos
  have htrig : Real.sin ((θ2 - θ1) / 2) * Real.sin ((θ4 - θ3) / 2)
      + Real.sin ((θ3 - θ2) / 2) * Real.sin ((θ4 - θ1) / 2)
      = Real.sin ((θ3 - θ1) / 2) * Real.sin ((θ4 - θ2) / 2) := by
    have h := trig_aux (a := θ2 - θ1) (b := θ3 - θ2) (c := θ4 - θ3)
    have b1 : ((θ2 - θ1) + (θ3 - θ2) + (θ4 - θ3)) / 2 = (θ4 - θ1) / 2 := by ring
    have b2 : ((θ2 - θ1) + (θ3 - θ2)) / 2 = (θ3 - θ1) / 2 := by ring
    have b3 : ((θ3 - θ2) + (θ4 - θ3)) / 2 = (θ4 - θ2) / 2 := by ring
    rw [b1, b2, b3] at h
    exact h
  rw [T12, T23, T34, T41, T13, T24]
  linear_combination 4 * √(R - r1) * √(R - r2) * √(R - r3) * √(R - r4) * htrig

set_option linter.unusedVariables false in
/-- **Casey's theorem for four circles in arbitrary cyclic order.** In the Euclidean plane, write
$d(p, q)$ for the distance between points $p$ and $q$. Let $O$ be a point and $R$ a real number, and
let $c_1, c_2, c_3, c_4$ be points and $r_1, r_2, r_3, r_4$ real numbers with $0 < r_i < R$ and
$d(c_i, O) + r_i = R$ for each $i$. Thus $R > 0$, and the circle with center $c_i$ and radius $r_i$
is internally tangent to the circle with center $O$ and radius $R$. Suppose any two of the four
inner circles are disjoint, that is $r_i + r_j < d(c_i, c_j)$ for $i \ne j$, and that
$c_i - O = d(c_i, O)(\cos\theta_i, \sin\theta_i)$ for real numbers
$\theta_1 < \theta_2 < \theta_3 < \theta_4 < \theta_1 + 2\pi$. For each pair $(i, j)$ among
$(1, 2), (2, 3), (3, 4), (4, 1), (1, 3), (2, 4)$ let $t_{ij} > 0$ satisfy
$t_{ij}^2 = d(c_i, c_j)^2 - (r_i - r_j)^2$, so that $t_{ij}$ is the length of an outer common
tangent. Then $t_{12} t_{34} + t_{23} t_{41} = t_{13} t_{24}$.

Unlike the version of Casey's theorem that requires each consecutive pair of centers to make a
positive oriented angle at $O$, a gap between consecutive directions may be at least $\pi$.

Proves `Wanted` entry `casey_theorem_cyclic_order`.

Source: https://en.wikipedia.org/wiki/Casey%27s_theorem
-/
theorem casey_theorem_cyclic_order {O c1 c2 c3 c4 : EuclideanSpace ℝ (Fin 2)}
    {R r1 r2 r3 r4 t12 t23 t34 t41 t13 t24 θ1 θ2 θ3 θ4 : ℝ}
    (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3) (hr4 : 0 < r4)
    (hlt1 : r1 < R) (hlt2 : r2 < R) (hlt3 : r3 < R) (hlt4 : r4 < R)
    (hinner1 : dist c1 O + r1 = R)
    (hinner2 : dist c2 O + r2 = R)
    (hinner3 : dist c3 O + r3 = R)
    (hinner4 : dist c4 O + r4 = R)
    (hdisj12 : r1 + r2 < dist c1 c2)
    (hdisj23 : r2 + r3 < dist c2 c3)
    (hdisj34 : r3 + r4 < dist c3 c4)
    (hdisj41 : r4 + r1 < dist c4 c1)
    (hdisj13 : r1 + r3 < dist c1 c3)
    (hdisj24 : r2 + r4 < dist c2 c4)
    (ht12 : t12 ^ 2 = dist c1 c2 ^ 2 - (r1 - r2) ^ 2)
    (ht23 : t23 ^ 2 = dist c2 c3 ^ 2 - (r2 - r3) ^ 2)
    (ht34 : t34 ^ 2 = dist c3 c4 ^ 2 - (r3 - r4) ^ 2)
    (ht41 : t41 ^ 2 = dist c4 c1 ^ 2 - (r4 - r1) ^ 2)
    (ht13 : t13 ^ 2 = dist c1 c3 ^ 2 - (r1 - r3) ^ 2)
    (ht24 : t24 ^ 2 = dist c2 c4 ^ 2 - (r2 - r4) ^ 2)
    (ht12pos : 0 < t12) (ht23pos : 0 < t23) (ht34pos : 0 < t34)
    (ht41pos : 0 < t41) (ht13pos : 0 < t13) (ht24pos : 0 < t24)
    (hθ12 : θ1 < θ2) (hθ23 : θ2 < θ3) (hθ34 : θ3 < θ4) (hθ41 : θ4 < θ1 + 2 * Real.pi)
    (hc1 : c1 - O = dist c1 O • !₂[Real.cos θ1, Real.sin θ1])
    (hc2 : c2 - O = dist c2 O • !₂[Real.cos θ2, Real.sin θ2])
    (hc3 : c3 - O = dist c3 O • !₂[Real.cos θ3, Real.sin θ3])
    (hc4 : c4 - O = dist c4 O • !₂[Real.cos θ4, Real.sin θ4])
    : t12 * t34 + t23 * t41 = t13 * t24 := by
  exact casey_theorem_cyclic_order_core hlt1 hlt2 hlt3 hlt4 hinner1 hinner2
    hinner3 hinner4 ht12 ht23 ht34 ht41 ht13 ht24 ht12pos ht23pos ht34pos ht41pos
    ht13pos ht24pos hθ12 hθ23 hθ34 hθ41 hc1 hc2 hc3 hc4

end MetaMathlibExt
