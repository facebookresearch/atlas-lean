/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Convex.PathConnected

/-!
# The disk as a type III domain with positively oriented boundary

For a disk of positive radius, both vertical and horizontal slices lie between continuous
chord bounds. These two slice descriptions give the type III property. The counterclockwise
boundary has positive orientation: rotating its velocity by a positive right angle gives a
normal pointing toward the center.
-/

public section

open Set Metric Complex Filter
open scoped Topology Real

namespace DiskGreenDomain

private theorem chord {r d e : ℝ} (hr : 0 < r) :
    d ^ 2 + e ^ 2 < r ^ 2 ↔ |d| < r ∧ |e| < Real.sqrt (r ^ 2 - d ^ 2) := by
  have hd : |d| < r ↔ d ^ 2 < r ^ 2 := by
    rw [← abs_of_pos hr, ← sq_lt_sq, sq_abs]
  rw [hd, Real.lt_sqrt (abs_nonneg e), sq_abs]
  constructor
  · intro h; constructor <;> linarith [sq_nonneg e]
  · rintro ⟨-, h⟩; linarith

private theorem translated_chord {a b x y r : ℝ} (hr : 0 < r) :
    (x - a) ^ 2 + (y - b) ^ 2 < r ^ 2 ↔
      x ∈ Ioo (a - r) (a + r) ∧ y ∈ Ioo (b - Real.sqrt (r ^ 2 - (x - a) ^ 2))
        (b + Real.sqrt (r ^ 2 - (x - a) ^ 2)) := by
  rw [chord hr, abs_lt, abs_lt]
  simp only [mem_Ioo]; constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **Horizontal and vertical chords of an open disk.**
Let $c=a+ib$ and $r>0$. A point $z=x+iy$ lies in the open disk of center $c$ and radius $r$
exactly when $a-r<x<a+r$ and $b-\sqrt{r^2-(x-a)^2}<y<b+\sqrt{r^2-(x-a)^2}$.
Equivalently, $b-r<y<b+r$ and $a-\sqrt{r^2-(y-b)^2}<x<a+\sqrt{r^2-(y-b)^2}$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.6, Exercise 10.6.1, p. 133, with the type I and II descriptions on p. 129. The explicit chord
formulas are derived here. -/
theorem mem_disk_chords (c z : ℂ) {r : ℝ} (hr : 0 < r) :
    (z ∈ ball c r ↔ z.re ∈ Ioo (c.re - r) (c.re + r) ∧
      z.im ∈ Ioo (c.im - Real.sqrt (r ^ 2 - (z.re - c.re) ^ 2))
        (c.im + Real.sqrt (r ^ 2 - (z.re - c.re) ^ 2))) ∧
    (z ∈ ball c r ↔ z.im ∈ Ioo (c.im - r) (c.im + r) ∧
      z.re ∈ Ioo (c.re - Real.sqrt (r ^ 2 - (z.im - c.im) ^ 2))
        (c.re + Real.sqrt (r ^ 2 - (z.im - c.im) ^ 2))) := by
  have hs : z ∈ ball c r ↔ (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 < r ^ 2 := by
    rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr.le,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, sub_im, sq]
  refine ⟨hs.trans (translated_chord hr), hs.trans ?_⟩
  rw [add_comm]; exact translated_chord hr

/-- **Sharp inward step along the left normal of a circle.**
Let $c\in\mathbb{C}$ and $r>0$. For $t\in\mathbb{R}$ let $\gamma(t)=c+r e^{it}$ and
$n(t)=i\gamma'(t)$. For every real $t$ and $\varepsilon$, the point
$\gamma(t)+\varepsilon n(t)$ lies in the open disk of center $c$ and radius $r$ exactly when
$0<\varepsilon<2$. This uses the rotated velocity itself, not a unit normal.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.6, Definition 10.6.2,
p. 128, and posed as an exercise in §10.6, Exercise 10.6.1, p. 133. The source asks for all
sufficiently small positive steps; the exact range is derived here. -/
theorem left_normal_step_mem_disk_iff (c : ℂ) {r : ℝ} (hr : 0 < r) (t ε : ℝ) :
    circleMap c r t + ε • (I * deriv (circleMap c r) t) ∈ ball c r ↔ ε ∈ Ioo 0 2 := by
  have hn : I * deriv (circleMap c r) t = -circleMap 0 r t := by
    rw [deriv_circleMap, mul_comm I, mul_assoc, I_mul_I, mul_neg_one]
  have h : circleMap c r t + ε • (I * deriv (circleMap c r) t) - c =
      (1 - ε) • circleMap 0 r t := by
    rw [hn, add_sub_right_comm, circleMap_sub_center, sub_smul, one_smul, smul_neg, sub_eq_add_neg]
  have hlt : |1 - ε| * r < r ↔ |1 - ε| < 1 := by
    simpa only [one_mul] using (mul_lt_mul_iff_left₀ hr : |1 - ε| * r < 1 * r ↔ |1 - ε| < 1)
  rw [mem_ball, dist_eq_norm, h, norm_smul, norm_circleMap_zero, Real.norm_eq_abs, abs_of_pos hr,
    hlt, abs_lt, mem_Ioo]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

/-- **An open disk is a type III domain with its counterclockwise boundary orientation.**
Fix $c\in\mathbb{C}$ and $r>0$, and identify $z=x+iy$ with $(x,y)\in\mathbb{R}^2$.
The open disk $D=B(c,r)$ is bounded and connected. For some $a<b$ and two continuous functions
$f,g$ on $[a,b]$, membership in $D$ is equivalent to $a<x<b$ and $f(x)<y<g(x)$.
There is also such a description with $x$ and $y$ interchanged, using its own interval and bounds.
Its boundary is exactly the trace of $\gamma(t)=c+r e^{it}$ over one turn. This $C^1$ curve has
nonzero velocity, is closed, and is injective before the final endpoint. Every boundary point
is approached from outside the closed disk. At each parameter $t$ the left normal $i\gamma'(t)$
points into $D$ for all sufficiently small positive steps.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.6, Exercise 10.6.1, p. 133; Definitions 10.6.1–10.6.2, p. 128, and the type III condition,
p. 129. -/
theorem disk_typeIII_and_positive_orientation (c : ℂ) {r : ℝ} (hr : 0 < r) :
    let D := ball c r
    let γ := circleMap c r
    IsOpen D ∧ Bornology.IsBounded D ∧ IsConnected D ∧
    (∃ (a b : ℝ) (f g : ℝ → ℝ), a < b ∧ ContinuousOn f (Icc a b) ∧ ContinuousOn g (Icc a b) ∧
      ∀ z : ℂ, z ∈ D ↔ z.re ∈ Ioo a b ∧ z.im ∈ Ioo (f z.re) (g z.re)) ∧
    (∃ (a b : ℝ) (f g : ℝ → ℝ), a < b ∧ ContinuousOn f (Icc a b) ∧ ContinuousOn g (Icc a b) ∧
      ∀ z : ℂ, z ∈ D ↔ z.im ∈ Ioo a b ∧ z.re ∈ Ioo (f z.im) (g z.im)) ∧
    γ '' Icc 0 (2 * π) = frontier D ∧ frontier D ⊆ closure (closure D)ᶜ ∧
    γ 0 = γ (2 * π) ∧ InjOn γ (Ico 0 (2 * π)) ∧ ContDiff ℝ 1 γ ∧
    (∀ t, deriv γ t ≠ 0) ∧ ∀ t, ∀ᶠ ε in 𝓝[>] (0 : ℝ), γ t + ε • (I * deriv γ t) ∈ D := by
  dsimp only
  refine ⟨isOpen_ball, isBounded_ball, (convex_ball c r).isConnected ⟨c, mem_ball_self hr⟩,
    ?_, ?_, ?_, ?_, ?_, injOn_circleMap_of_abs_sub_le' hr.ne' (by simp), contDiff_circleMap c r,
    fun _ => deriv_circleMap_ne_zero hr.ne', ?_⟩
  · refine ⟨c.re - r, c.re + r, fun x => c.im - Real.sqrt (r ^ 2 - (x - c.re) ^ 2),
      fun x => c.im + Real.sqrt (r ^ 2 - (x - c.re) ^ 2), by linarith, ?_, ?_,
      fun z => (mem_disk_chords c z hr).1⟩
    all_goals fun_prop
  · refine ⟨c.im - r, c.im + r, fun y => c.re - Real.sqrt (r ^ 2 - (y - c.im) ^ 2),
      fun y => c.re + Real.sqrt (r ^ 2 - (y - c.im) ^ 2), by linarith, ?_, ?_,
      fun z => (mem_disk_chords c z hr).2⟩
    all_goals fun_prop
  · rw [frontier_ball c hr.ne']
    apply Subset.antisymm
    · rintro _ ⟨t, -, rfl⟩; exact circleMap_mem_sphere c hr.le t
    · have hIoc := image_circleMap_Ioc c r
      rw [abs_of_pos hr] at hIoc
      rw [← hIoc]; exact image_mono Ioc_subset_Icc_self
  · rw [closure_compl, closure_ball c hr.ne', interior_closedBall c hr.ne', frontier_ball c hr.ne']
    exact fun z hz h => (mem_sphere.mp hz).not_lt h
  · simpa only [zero_add] using ((periodic_circleMap c r) 0).symm
  · intro t
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 2 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with ε hε hε₂ using (left_normal_step_mem_disk_iff c hr t ε).mpr ⟨hε, hε₂⟩

end DiskGreenDomain
