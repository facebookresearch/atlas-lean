/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import MathlibExt.Analysis.Complex.UpperHalfPlane.HyperbolicArea
import Mathlib.Topology.Algebra.Order.Field

/-!
# The modulus of continuity of a semicircle graph

The upper and lower branches of the unit circle are smooth between the two endpoints. For any
bound on the horizontal displacement, the largest allowed height change is attained by a pair
with one point at an endpoint.
-/

public section

open Set Real Filter
open scoped ContDiff Topology

namespace SemicircleModulus

local notation "height" => UpperHalfPlane.semicircleHeight 0 1

private theorem height_eq : height = fun x : ℝ => √(1 - x ^ 2) := by
  funext x; simp [UpperHalfPlane.semicircleHeight]

private theorem radicand {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : 0 ≤ 1 - x ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)]

/-- **Smooth upper and lower graphs of the unit circle.**
For $-1<x<1$, the solutions of $x^2+y^2=1$ are precisely $y=h(x)$ and $y=-h(x)$, where
$h(x)=\sqrt{1-x^2}>0$. Both branches are smooth at $x$.

Source: solving for the upper and lower branches near $(0,1)$ and $(0,-1)$ and for the left
branch near $(-1,0)$ is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.5, Exercise 8.5.1(a–c), p. 58.
The statement on the entire open coordinate interval and smoothness of all orders are derived here.
-/
theorem branches {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    0 < height x ∧ ContDiffAt ℝ ∞ height x ∧ ContDiffAt ℝ ∞ (fun t => -height t) x ∧
      ∀ y : ℝ, x ^ 2 + y ^ 2 = 1 ↔ y = height x ∨ y = -height x := by
  have hp : 0 < 1 - x ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)]
  have hs : ContDiffAt ℝ ∞ height x := by
    rw [height_eq]
    exact (show ContDiffAt ℝ ∞ (fun t : ℝ => 1 - t ^ 2) x by fun_prop).sqrt hp.ne'
  refine ⟨by rw [height_eq]; exact sqrt_pos.mpr hp, hs, hs.neg, fun y => ?_⟩
  have hsq : height x ^ 2 = 1 - x ^ 2 := by rw [height_eq]; exact sq_sqrt hp.le
  constructor
  · intro h; apply sq_eq_sq_iff_eq_or_eq_neg.mp; linarith
  · rintro (rfl | rfl) <;> nlinarith

private theorem height_abs (x : ℝ) : height |x| = height x := by simp [height_eq, sq_abs]

private theorem ordered_bound {s t d : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hd : t - s ≤ d) (hd₁ : d ≤ 1) : height s - height t ≤ √(d * (2-d)) := by
  have hsn : 0 ≤ height s := by rw [height_eq]; exact sqrt_nonneg _
  have htn : 0 ≤ height t := by rw [height_eq]; exact sqrt_nonneg _
  have hss : height s ^ 2 = 1 - s ^ 2 := by
    rw [height_eq]; exact sq_sqrt (radicand ⟨by linarith, hst.trans ht⟩)
  have hts : height t ^ 2 = 1 - t ^ 2 := by
    rw [height_eq]; exact sq_sqrt (radicand ⟨by linarith, ht⟩)
  have horder : height t ≤ height s := by
    rw [height_eq]; exact sqrt_le_sqrt (by nlinarith [sq_le_sq' (by linarith) hst])
  have hbound : (height s - height t) ^ 2 ≤ t ^ 2 - s ^ 2 := by
    nlinarith [mul_nonneg htn (sub_nonneg.mpr horder)]
  have hlen : 0 ≤ t - s := sub_nonneg.mpr hst
  have hgap : t ^ 2 - s ^ 2 ≤ (t-s) * (2-(t-s)) := by
    nlinarith [mul_nonneg hlen (sub_nonneg.mpr ht)]
  have hadd : (t-s) * (2-(t-s)) ≤ d * (2-d) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 2-d-(t-s) by linarith)]
  have hrad := sq_sqrt (mul_nonneg (hlen.trans hd) (show 0 ≤ 2-d by linarith))
  nlinarith [sqrt_nonneg (d * (2-d))]

/-- **Exact maximum height variation of a semicircle.**
For $\delta\ge0$, write $d=\min(\delta,1)$. Among $x,y\in[-1,1]$ with $|x-y|\le\delta$,
the largest value of $|h(x)-h(y)|$ is $\sqrt{d(2-d)}$, where $h(x)=\sqrt{1-x^2}$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.5, Exercise
8.5.1, p. 58, poses a local graph problem for the circle. The optimal modulus on the closed
interval, including saturation for $\delta\ge1$, is derived here. -/
theorem greatest_variation {δ : ℝ} (hδ : 0 ≤ δ) :
    let d := min δ 1
    IsGreatest {z : ℝ | ∃ x ∈ Icc (-1 : ℝ) 1, ∃ y ∈ Icc (-1 : ℝ) 1,
      |x - y| ≤ δ ∧ |height x - height y| = z} (√(d * (2 - d))) := by
  let d := min δ 1
  have hd₀ : 0 ≤ d := le_min hδ zero_le_one
  have hd₁ : d ≤ 1 := min_le_right ..
  have hdδ : d ≤ δ := min_le_left ..
  constructor
  · refine ⟨1 - d, ⟨by linarith, by linarith⟩, 1, ⟨by norm_num, le_rfl⟩, ?_, ?_⟩
    · simpa [abs_of_nonneg hd₀] using hdδ
    · rw [height_eq]
      change |√(1 - (1-d)^2) - √(1 - (1:ℝ)^2)| = √(d*(2-d))
      rw [show 1 - (1-d)^2 = d*(2-d) by ring]; simp
  · rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    have hX : |x| ≤ 1 := abs_le.mpr hx
    have hY : |y| ≤ 1 := abs_le.mpr hy
    have hrad := (abs_abs_sub_abs_le_abs_sub x y).trans hxy
    have le_one (u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) (h : abs (|u| - |v|) ≤ δ) :
        height u - height v ≤ √(d * (2-d)) := by
      by_cases huv : |u| ≤ |v|
      · rw [← height_abs u, ← height_abs v]
        apply ordered_bound (abs_nonneg _) huv hv _ hd₁
        apply le_min ((le_abs_self _).trans (by rwa [abs_sub_comm] at h))
        linarith [abs_nonneg u]
      · have H : height u ≤ height v := by
          rw [height_eq]; apply sqrt_le_sqrt
          have := sq_le_sq.mpr (le_of_not_ge huv); linarith
        exact (sub_nonpos.mpr H).trans (sqrt_nonneg _)
    exact abs_le.mpr ⟨by linarith [le_one y x hY hX (by rwa [abs_sub_comm])], le_one x y hX hY hrad⟩

private theorem endpoint {t : ℝ} (ht : 0 ≤ t) : height (1 - t) = √t * √(2 - t) := by
  simp only [height_eq]
  rw [show 1 - (1-t)^2 = t * (2-t) by ring, sqrt_mul ht]

/-- **Optimal Hölder exponent at the endpoint of the semicircle.**
For $h(x)=\sqrt{1-x^2}$ on $[-1,1]$, the bound $|h(x)-h(y)|\le\sqrt{2}\sqrt{|x-y|}$ holds.
For every $q>1/2$, $K\ge0$ and $\varepsilon>0$, there is an $x$ in this interval with
$0<1-x<\varepsilon$ and $|h(x)-h(1)|>K(1-x)^q$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.5, Exercise
8.5.1, p. 58, asks for local circle graphs. The global half-Hölder estimate and the endpoint
obstruction for higher exponents are derived here. -/
theorem endpoint_exponent :
    (∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |height x - height y| ≤ √2 * √|x-y|) ∧
    ∀ q : ℝ, 1/2 < q → ∀ K : ℝ, 0 ≤ K → ∀ ε > 0, ∃ x ∈ Icc (-1 : ℝ) 1,
      0 < 1-x ∧ 1-x < ε ∧ K * (1-x) ^ q < |height x - height 1| := by
  constructor
  · intro x hx y hy
    let δ := |x-y|
    let d := min δ 1
    have hd : 0 ≤ d := le_min (abs_nonneg _) zero_le_one
    have H := (greatest_variation (δ := δ) (abs_nonneg _)).2 ⟨x, hx, y, hy, le_rfl, rfl⟩
    refine H.trans ?_
    rw [← sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply sqrt_le_sqrt
    change d * (2-d) ≤ 2 * δ
    nlinarith [show d ≤ δ from min_le_left .., sq_nonneg d]
  · intro q hq K _ ε hε
    have he : 0 < q - 1/2 := sub_pos.mpr hq
    have ht : Tendsto (fun t : ℝ => K * t ^ (q - 1/2)) (𝓝[>] 0) (𝓝 0) := by
      have H := ((continuous_rpow_const he.le).continuousAt (x := (0 : ℝ))).tendsto
      simpa only [zero_rpow he.ne', mul_zero] using (H.mono_left nhdsWithin_le_nhds).const_mul K
    have hi : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 (min 1 ε) := Ioo_mem_nhdsGT (lt_min zero_lt_one hε)
    obtain ⟨t, hmem, hsmall⟩ := (hi.and (ht.eventually (gt_mem_nhds zero_lt_one))).exists
    obtain ⟨h1, hε'⟩ := lt_min_iff.mp hmem.2
    refine ⟨1-t, ⟨by linarith, by linarith [hmem.1]⟩, by linarith [hmem.1], by linarith, ?_⟩
    rw [show 1 - (1-t) = t by ring, show height 1 = 0 by norm_num [height_eq], sub_zero,
      abs_of_nonneg (show 0 ≤ height (1 - t) by rw [height_eq]; exact sqrt_nonneg _),
      endpoint hmem.1.le]
    have hr : t ^ q = t ^ (q-1/2) * √t := by
      rw [sqrt_eq_rpow, ← rpow_add hmem.1]; congr 1; ring
    rw [hr, ← mul_assoc, mul_comm (√t)]
    exact mul_lt_mul_of_pos_right (hsmall.trans_le (one_le_sqrt.mpr (by linarith)))
      (sqrt_pos.mpr hmem.1)

end SemicircleModulus
