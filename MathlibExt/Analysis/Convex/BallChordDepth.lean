/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Sharp clearance along a chord of a Euclidean ball

A point a fraction $t$ along a chord lies deeper inside a closed Euclidean ball when its
endpoints are farther apart. Stewart's theorem gives the distance bound; two boundary points
of a planar disk realize it. Thus the guaranteed radius of a closed ball around that point
is exact, including diameters and endpoint parameters.
-/

public section

open Metric Set AffineMap

namespace BallChordDepth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P : Type*} [MetricSpace P] [NormedAddTorsor E P]

private theorem weighted_dist (c x y : P) {t : ℝ} (ht : t ∈ Icc 0 1) :
    dist c (lineMap x y t) ^ 2 = (1 - t) * dist c x ^ 2 + t * dist c y ^ 2 -
      t * (1 - t) * dist x y ^ 2 := by
  by_cases he : x = y
  · subst y; simp; ring
  rcases ht.1.eq_or_lt with h | h
  · subst t; simp
  rcases ht.2.eq_or_lt with h' | h'
  · subst t; simp
  have H := EuclideanGeometry.dist_sq_mul_dist_add_dist_sq_mul_dist c x y (lineMap x y t)
    ((sbtw_lineMap_iff.mpr ⟨he, h, h'⟩).angle₁₂₃_eq_pi)
  rw [dist_left_lineMap, dist_right_lineMap, Real.norm_of_nonneg h.le,
    Real.norm_of_nonneg (sub_nonneg.mpr h'.le)] at H
  apply mul_right_cancel₀ (dist_pos.mpr he).ne'
  linarith only [H]

/-- **Radial bound for a chord in a closed Euclidean ball.**
Let $x,y$ lie in the closed ball of radius $R$ about $c$ in a real inner product affine space,
let $0\le d\le\operatorname{dist}(x,y)$ and $0\le t\le1$. The point $p=(1-t)x+ty$ has
distance at most $\sqrt{R^2-t(1-t)d^2}$ from $c$.

Source: proved here. -/
theorem radial_bound {c x y : P} {R t d : ℝ} (hx : x ∈ closedBall c R) (hy : y ∈ closedBall c R)
    (hd : 0 ≤ d) (hxy : d ≤ dist x y) (ht : t ∈ Icc 0 1) :
    dist c (lineMap x y t) ≤ Real.sqrt (R ^ 2 - t * (1 - t) * d ^ 2) := by
  apply Real.le_sqrt_of_sq_le; rw [weighted_dist c x y ht]
  have hx' : dist c x ≤ R := (dist_comm ..).trans_le hx
  have hy' : dist c y ≤ R := (dist_comm ..).trans_le hy
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hx' 2) (sub_nonneg.mpr ht.2)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hy' 2) ht.1
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hxy 2)
    (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
  linarith

/-- **Equality in the interior chord bound.**
Let $x,y$ lie in a closed ball of radius $R$ about $c$ in a real inner product affine space,
and let $0<t<1$. The distance from $c$ to $(1-t)x+ty$ equals
$\sqrt{R^2-t(1-t)\operatorname{dist}(x,y)^2}$ if and only if both endpoints are on the
sphere of radius $R$ about $c$.

Source: proved here. -/
theorem equality_iff {c x y : P} {R t : ℝ} (hx : x ∈ closedBall c R) (hy : y ∈ closedBall c R)
    (ht : t ∈ Ioo 0 1) :
    dist c (lineMap x y t) = Real.sqrt (R ^ 2 - t * (1 - t) * dist x y ^ 2) ↔
      x ∈ sphere c R ∧ y ∈ sphere c R := by
  have hx' : dist c x ≤ R := (dist_comm ..).trans_le hx
  have hy' : dist c y ≤ R := (dist_comm ..).trans_le hy
  have hw := weighted_dist c x y (Ioo_subset_Icc_self ht)
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hx' 2) (sub_nonneg.mpr ht.2.le)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hy' 2) ht.1.le
  have hn : 0 ≤ R ^ 2 - t * (1 - t) * dist x y ^ 2 := by
    linarith [sq_nonneg (dist c (lineMap x y t))]
  constructor
  · intro he
    have heq := congrArg (fun z : ℝ => z ^ 2) he
    change dist c (lineMap x y t) ^ 2 = (Real.sqrt _) ^ 2 at heq
    rw [Real.sq_sqrt hn] at heq
    constructor
    · change dist x c = R; rw [dist_comm]; apply le_antisymm hx'; by_contra! h
      have hlt := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h dist_nonneg (by decide : 2 ≠ 0))
        (sub_pos.mpr ht.2); nlinarith only [hw, hlt, h₂, heq, Real.sq_sqrt hn]
    · change dist y c = R; rw [dist_comm]; apply le_antisymm hy'; by_contra! h
      have hlt := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h dist_nonneg (by decide : 2 ≠ 0)) ht.1
      nlinarith only [hw, h₁, hlt, heq, Real.sq_sqrt hn]
  · rintro ⟨h, k⟩; have ha : dist c x = R := (dist_comm ..).trans h
    have hb : dist c y = R := (dist_comm ..).trans k
    rw [ha, hb] at hw
    rw [← Real.sqrt_sq (dist_nonneg (x := c) (y := lineMap x y t))]; congr 1; linarith

private theorem endpoints {R d : ℝ} (hR : 0 ≤ R) (hd : 0 ≤ d) (hmax : d ≤ 2 * R) :
    ∃ x y : ℂ, dist 0 x = R ∧ dist 0 y = R ∧ dist x y = d := by
  let a := Real.sqrt (R ^ 2 - (d / 2) ^ 2)
  have hdR : (d / 2) ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have ha : a ^ 2 = R ^ 2 - (d / 2) ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hdR)
  let x : ℂ := ⟨a, d / 2⟩; let y : ℂ := ⟨a, -(d / 2)⟩
  have hx : ‖x‖ ^ 2 = R ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [x]; nlinarith
  have hy : ‖y‖ ^ 2 = R ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [y]; nlinarith
  have hxy : ‖x - y‖ ^ 2 = d ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [x, y]; ring
  exact ⟨x, y, by rw [dist_zero_left]; nlinarith [norm_nonneg x],
    by rw [dist_zero_left]; nlinarith [norm_nonneg y],
    by rw [dist_eq_norm]; nlinarith [norm_nonneg (x - y)]⟩

private theorem inside_disk {p : ℂ} {r R : ℝ} (hr : 0 ≤ r) (h : closedBall p r ⊆ closedBall 0 R) :
    r + ‖p‖ ≤ R := by
  by_cases hp : p = 0
  · subst p; have H := h (a := (r : ℂ)) (by simp [Complex.norm_real, abs_of_nonneg hr])
    simpa [Complex.norm_real, abs_of_nonneg hr] using H
  have hn : 0 < ‖p‖ := norm_pos_iff.mpr hp
  let u := (r / ‖p‖) • p
  have hu : ‖u‖ = r := by
    rw [norm_smul_of_nonneg (div_nonneg hr hn.le)]; field_simp
  have H := h (a := p + u) (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hu])
  rw [mem_closedBall, dist_zero_right, show p + u = (1 + r / ‖p‖) • p by rw [add_smul, one_smul],
    norm_smul_of_nonneg (by positivity)] at H
  rwa [add_mul, one_mul, div_mul_cancel₀ _ hn.ne', add_comm] at H

/-- **Largest guaranteed ball around a point of a planar chord.**
Fix a disk of radius $R\ge0$ centered at zero, a lower bound $0\le d\le2R$ on the chord
length, and a parameter $0\le t\le1$. The largest nonnegative radius $r$ such that the closed
ball of radius $r$ about $(1-t)x+ty$ stays in the disk for every pair of disk points $x,y$
at distance at least $d$ is $R-\sqrt{R^2-t(1-t)d^2}$.

Source: proved here. -/
theorem sharp_clearance {R d t : ℝ} (hR : 0 ≤ R) (hd : 0 ≤ d) (hmax : d ≤ 2 * R)
    (ht : t ∈ Icc 0 1) :
    IsGreatest {r : ℝ | 0 ≤ r ∧ ∀ x ∈ closedBall (0 : ℂ) R, ∀ y ∈ closedBall (0 : ℂ) R,
      d ≤ dist x y → closedBall (lineMap x y t) r ⊆ closedBall 0 R}
      (R - Real.sqrt (R ^ 2 - t * (1 - t) * d ^ 2)) := by
  let s := Real.sqrt (R ^ 2 - t * (1 - t) * d ^ 2)
  have hpos := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg d)
  have hs : s ≤ R := Real.sqrt_le_iff.mpr ⟨hR, by linarith⟩
  refine ⟨⟨sub_nonneg.mpr hs, fun x hx y hy hxy => closedBall_subset_closedBall' ?_⟩, ?_⟩
  · have hb := radial_bound hx hy hd hxy ht; rw [dist_comm] at hb; linarith
  · rintro r ⟨hr, h⟩; obtain ⟨x, y, hx, hy, hxy⟩ := endpoints hR hd hmax
    have hxc : x ∈ closedBall (0 : ℂ) R := (dist_comm ..).trans_le hx.le
    have hyc : y ∈ closedBall (0 : ℂ) R := (dist_comm ..).trans_le hy.le
    have hw := weighted_dist (0 : ℂ) x y ht
    rw [hx, hy, hxy, dist_zero_left] at hw
    have he : ‖lineMap x y t‖ = s := by
      dsimp only [s]; rw [← Real.sqrt_sq (norm_nonneg (lineMap x y t))]
      congr 1; linarith
    have H := inside_disk hr (h x hxc y hyc hxy.ge); dsimp [s] at he; linarith

end BallChordDepth
