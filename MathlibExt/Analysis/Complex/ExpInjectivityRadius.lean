/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The complex exponential on Euclidean disks

Translating the principal logarithm to a chosen center gives a nearest point in every nonzero
exponential fiber. This determines which values are reached on an open or closed disk. At the
critical radius π the open disk is still injective, whereas the closed disk already contains
two points of the same fiber.
-/

public section

open Complex Set Metric
open scoped Real

namespace ExpInjectivityRadius

private theorem principal_norm_le (t : ℂ) : ‖log (exp t)‖ ≤ ‖t‖ := by
  by_cases h : |t.im| < π
  · rw [log_exp (abs_lt.mp h).1 (abs_lt.mp h).2.le]
  · have hi : |(log (exp t)).im| ≤ |t.im| := by
      rw [log_im]; exact (abs_arg_le_pi _).trans (le_of_not_gt h)
    have hs := sq_le_sq.mpr hi
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [Complex.sq_norm, normSq_apply, log_re, norm_exp, Real.log_exp]
    nlinarith only [hs]

private theorem lift_spec (c : ℂ) {w : ℂ} (hw : w ≠ 0) :
    exp (c + log (w / exp c)) = w ∧ dist (c + log (w / exp c)) c = ‖log (w / exp c)‖ := by
  constructor
  · rw [exp_add, exp_log (div_ne_zero hw (exp_ne_zero c))]; field_simp
  · rw [dist_eq_norm, add_sub_cancel_left]

/-- **A nearest logarithm to an arbitrary center.**
For $c\in\mathbb C$ and $w\ne0$, let $L=c+\operatorname{Log}(w/e^c)$, where Log is the
principal logarithm. Then $e^L=w$, and the least distance from $c$ to any logarithm of $w$
is $|L-c|=|\operatorname{Log}(w/e^c)|$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.5, Exercise
8.5.3(a–c), p. 58, asks about surjectivity, invertibility of the derivative, and infinite
fibers of the planar exponential map. The nearest-logarithm formula is derived here. -/
theorem nearest_logarithm (c : ℂ) {w : ℂ} (hw : w ≠ 0) :
    exp (c + log (w / exp c)) = w ∧
    IsLeast {d : ℝ | ∃ z : ℂ, exp z = w ∧ dist z c = d} ‖log (w / exp c)‖ := by
  obtain ⟨hl, hd⟩ := lift_spec c hw
  refine ⟨hl, ⟨⟨_, hl, hd⟩, ?_⟩⟩
  rintro _ ⟨z, rfl, rfl⟩
  rw [← exp_sub, dist_eq_norm]; exact principal_norm_le _

/-- **Images of open and closed disks under the complex exponential.**
Let $c\in\mathbb C$ and $r\in\mathbb R$. The image of the open disk about $c$ of radius $r$
consists precisely of the nonzero $w$ with $|\operatorname{Log}(w/e^c)|<r$. For the closed
disk the condition is $|\operatorname{Log}(w/e^c)|\le r$. Log is the principal logarithm.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.5, Exercise
8.5.3, p. 58, poses the global image and fiber questions. These disk image criteria are
derived here. -/
theorem disk_images (c : ℂ) (r : ℝ) :
    exp '' ball c r = {w | w ≠ 0 ∧ ‖log (w / exp c)‖ < r} ∧
    exp '' closedBall c r = {w | w ≠ 0 ∧ ‖log (w / exp c)‖ ≤ r} := by
  constructor <;> ext w <;> constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨exp_ne_zero _, ((nearest_logarithm c (exp_ne_zero z)).2.2 ⟨z, rfl, rfl⟩).trans_lt hz⟩
  · rintro ⟨hw, hr⟩; obtain ⟨hl, hd⟩ := lift_spec c hw
    exact ⟨_, hd.trans_lt hr, hl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨exp_ne_zero _, ((nearest_logarithm c (exp_ne_zero z)).2.2 ⟨z, rfl, rfl⟩).trans hz⟩
  · rintro ⟨hw, hr⟩; obtain ⟨hl, hd⟩ := lift_spec c hw
    exact ⟨_, hd.le.trans hr, hl⟩

private theorem inj_below (c : ℂ) {x y : ℂ} (hx : dist x c < π) (hy : dist y c < π)
    (he : exp x = exp y) : x = y := by
  have strip (z : ℂ) (h : dist z c < π) : -π < (z - c).im ∧ (z - c).im < π := by
    rw [dist_eq_norm] at h
    exact abs_lt.mp ((abs_im_le_norm (z - c)).trans_lt h)
  obtain ⟨hx₁, hx₂⟩ := strip x hx
  obtain ⟨hy₁, hy₂⟩ := strip y hy
  have H := exp_inj_of_neg_pi_lt_of_le_pi hx₁ hx₂.le hy₁ hy₂.le (by rw [exp_sub, exp_sub, he])
  exact sub_left_inj.mp H

/-- **Sharp injectivity radii for the complex exponential.**
For any center $c$ and real radius $r$, the complex exponential is injective on the open
Euclidean disk $B(c,r)$ if and only if $r\le\pi$. It is injective on the closed disk if and
only if $r<\pi$.

Source: local invertibility despite global noninjectivity is illustrated by the map in
Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.5, Exercise 8.5.3,
p. 58. The sharp radius and its different endpoint behavior for the two disks are derived here. -/
theorem injectivity_radii (c : ℂ) (r : ℝ) :
    (InjOn exp (ball c r) ↔ r ≤ π) ∧ (InjOn exp (closedBall c r) ↔ r < π) := by
  let p : ℂ := π * I
  have hp : ‖p‖ = π := by simp [p]
  have h₁ : dist (c + p) c = π := by rw [dist_eq_norm, add_sub_cancel_left, hp]
  have h₂ : dist (c - p) c = π := by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, hp]
  have he : exp (c + p) = exp (c - p) := by
    rw [exp_add, exp_sub, show exp p = -1 from exp_pi_mul_I]; ring
  have hn : c + p ≠ c - p := by
    intro H; have e := congrArg Complex.im H
    simp [p] at e; linarith [Real.pi_pos]
  constructor
  · refine ⟨fun h => le_of_not_gt fun hr => hn (h (h₁.trans_lt hr) (h₂.trans_lt hr) he), ?_⟩
    intro hr x hx y hy
    exact inj_below c ((mem_ball.mp hx).trans_le hr) ((mem_ball.mp hy).trans_le hr)
  · refine ⟨fun h => lt_of_not_ge fun hr => hn (h (h₁.le.trans hr) (h₂.le.trans hr) he), ?_⟩
    intro hr x hx y hy; exact inj_below c ((mem_closedBall.mp hx).trans_lt hr)
      ((mem_closedBall.mp hy).trans_lt hr)

end ExpInjectivityRadius
