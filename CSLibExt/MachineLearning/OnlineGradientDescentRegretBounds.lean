/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OnlineGradientDescentAnytime
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regret bounds of projected online gradient descent

Projected online gradient descent, with the iterates `ogdIterVarying` of
`OnlineGradientDescentAnytime`, on a set `K` of diameter at most `D`, with subgradients of norm at
most `G` on `K`. The projection only has to take values in `K` and to be nonexpansive towards the
points of `K`, `‖proj y - z‖ ≤ ‖y - z‖` for `z ∈ K`, as a Pythagorean projection is; it need not be
`1`-Lipschitz. At each round, the one-step inequality `ogd_descent_step` is applied to a
`1`-Lipschitz map of rank one that agrees with the projection at the round's gradient step and fixes
the comparator.

## Main results

* `ogd_regret_diameter_gradient`: Zinkevich's regret bounds, `D² √T / 2 + (√T - 1/2) G²` for the
  steps `1 / √(t + 1)` and `G D √T` for the constant step `D / (G √T)`.
* `ogd_dynamic_regret_path_length`: the dynamic regret against comparators in `K` whose path length
  is at most `L`: for a fixed step `η`, at most `(D² + 2 D L) / (2 η) + T η G² / 2` and at most
  Zinkevich's `7 D² / (4 η) + L D / η + T η G² / 2`; for `L ≥ 1` and the step `c √(L / T)`, at
  most a constant times `√(T L)`; and explicit constants for three tuned steps.

## References

* M. Zinkevich, "Online Convex Programming and Generalized Infinitesimal Gradient Ascent",
  Proceedings of the Twentieth International Conference on Machine Learning (ICML), 2003.
* E. Hazan, *Introduction to Online Convex Optimization*, 2nd edition, MIT Press, 2022.
-/

@[expose] public section

namespace Cslib.MachineLearning.OnlineGradientDescentRegretBounds

open Finset
open scoped InnerProductSpace
open Cslib.MachineLearning.OnlineGradientDescentAnytime

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The one-step inequality -/

-- The iterates stay in `K` when they start in `K` and the projection takes values in `K`.
theorem ogdIterVarying_mem {K : Set E} {proj : E → E} (hprojK : ∀ y, proj y ∈ K)
    (g : ℕ → E → E) (η : ℕ → ℝ) {x0 : E} (hx0 : x0 ∈ K) (t : ℕ) :
    ogdIterVarying proj g η x0 t ∈ K := by
  cases t with
  | zero =>
      simp only [ogdIterVarying]
      exact hx0
  | succ t =>
      simp only [ogdIterVarying]
      exact hprojK _

-- The one-step inequality for a map `proj` that is only nonexpansive towards the points of `K`:
-- `ogd_descent_step` applies to the `1`-Lipschitz map of rank one
-- `z ↦ u + (⟪z - u, y - u⟫ / ‖y - u‖²) • (proj y - u)`, which fixes `u` and agrees with `proj`
-- at `y = x - η • gt`.
theorem descent_step_of_nonexpansive {K : Set E} {proj : E → E}
    (hproj : ∀ y, ∀ z ∈ K, ‖proj y - z‖ ≤ ‖y - z‖) {u : E} (hu : u ∈ K) (x gt : E) {η : ℝ}
    (hη : 0 < η) :
    ⟪gt, x - u⟫_ℝ ≤
      (‖x - u‖ ^ 2 - ‖proj (x - η • gt) - u‖ ^ 2) / (2 * η) + η / 2 * ‖gt‖ ^ 2 := by
  obtain ⟨y, hy⟩ : ∃ y, y = x - η • gt := ⟨_, rfl⟩
  rw [← hy]
  have hba : ‖proj y - u‖ ≤ ‖y - u‖ := hproj y u hu
  let ψ : E → E := fun z => u + (⟪z - u, y - u⟫_ℝ / ‖y - u‖ ^ 2) • (proj y - u)
  have hψ : LipschitzWith 1 ψ := by
    refine LipschitzWith.of_dist_le_mul fun z z' => ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hdiff : ψ z - ψ z' = (⟪z - z', y - u⟫_ℝ / ‖y - u‖ ^ 2) • (proj y - u) := by
      simp only [ψ]
      rw [add_sub_add_left_eq_sub, ← sub_smul, ← sub_div, ← inner_sub_left,
        sub_sub_sub_cancel_right]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖y - u‖)]
    rcases eq_or_lt_of_le (norm_nonneg (y - u)) with h0 | hpos
    · rw [← h0]
      simp
    · have hin : |⟪z - z', y - u⟫_ℝ| ≤ ‖z - z'‖ * ‖y - u‖ := abs_real_inner_le_norm _ _
      have hne : ‖y - u‖ ≠ 0 := hpos.ne'
      calc |⟪z - z', y - u⟫_ℝ| / ‖y - u‖ ^ 2 * ‖proj y - u‖
          ≤ ‖z - z'‖ * ‖y - u‖ / ‖y - u‖ ^ 2 * ‖y - u‖ := by gcongr
        _ = ‖z - z'‖ := by field_simp
  have hψu : ψ u = u := by simp [ψ]
  have hψy : ψ y = proj y := by
    rcases eq_or_ne (y - u) 0 with h0 | h0
    · have hyu : y = u := sub_eq_zero.mp h0
      have hpu : proj y = u := by
        have h := hproj y u hu
        rw [hyu, sub_self, norm_zero] at h
        rw [hyu]
        exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
      simp [ψ, h0, hpu]
    · have hn : ‖y - u‖ ^ 2 ≠ 0 := by positivity
      simp only [ψ, real_inner_self_eq_norm_sq, div_self hn, one_smul]
      abel
  have h := ogd_descent_step ψ hψ x u gt hψu η hη
  rw [← hy, hψy] at h
  exact h

-- One round: the loss difference against a comparator `u t ∈ K` is at most the descent bound.
theorem round_le {K : Set E} {proj : E → E} (hprojK : ∀ y, proj y ∈ K)
    (hproj : ∀ y, ∀ z ∈ K, ‖proj y - z‖ ≤ ‖y - z‖) {f : ℕ → E → ℝ} {g : ℕ → E → E}
    (hsub : ∀ t, ∀ x ∈ K, ∀ y ∈ K, f t x + ⟪g t x, y - x⟫_ℝ ≤ f t y) {η : ℕ → ℝ}
    (hη : ∀ t, 0 < η t) {x0 : E} (hx0 : x0 ∈ K) {u : ℕ → E} (hu : ∀ t, u t ∈ K) (t : ℕ) :
    f t (ogdIterVarying proj g η x0 t) - f t (u t) ≤
      (‖ogdIterVarying proj g η x0 t - u t‖ ^ 2 -
          ‖ogdIterVarying proj g η x0 (t + 1) - u t‖ ^ 2) / (2 * η t) +
        η t / 2 * ‖g t (ogdIterVarying proj g η x0 t)‖ ^ 2 := by
  have hs := hsub t _ (ogdIterVarying_mem hprojK g η hx0 t) (u t) (hu t)
  have hd := descent_step_of_nonexpansive hproj (hu t) (ogdIterVarying proj g η x0 t)
    (g t (ogdIterVarying proj g η x0 t)) (hη t)
  have hstep : ogdIterVarying proj g η x0 (t + 1) =
      proj (ogdIterVarying proj g η x0 t - η t • g t (ogdIterVarying proj g η x0 t)) := by
    simp only [ogdIterVarying]
  rw [hstep]
  have hinner : ⟪g t (ogdIterVarying proj g η x0 t), u t - ogdIterVarying proj g η x0 t⟫_ℝ =
      -⟪g t (ogdIterVarying proj g η x0 t), ogdIterVarying proj g η x0 t - u t⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  linarith

/-! ### Moving comparators -/

-- Moving the comparator changes a squared distance by at most `2 D` times the move.
omit [InnerProductSpace ℝ E] in
theorem sq_norm_sub_sub_sq_norm_sub_le {p q r : E} {D : ℝ} (hq : ‖p - q‖ ≤ D)
    (hr : ‖p - r‖ ≤ D) : ‖p - q‖ ^ 2 - ‖p - r‖ ^ 2 ≤ 2 * D * ‖q - r‖ := by
  have h1 : |‖p - q‖ - ‖p - r‖| ≤ ‖q - r‖ := by
    have h := abs_norm_sub_norm_le (p - q) (p - r)
    rwa [sub_sub_sub_cancel_left, norm_sub_rev r q] at h
  have hsum : ‖p - q‖ + ‖p - r‖ ≤ 2 * D := by linarith
  have hnn : 0 ≤ ‖p - q‖ + ‖p - r‖ := by positivity
  calc ‖p - q‖ ^ 2 - ‖p - r‖ ^ 2 = (‖p - q‖ - ‖p - r‖) * (‖p - q‖ + ‖p - r‖) := by ring
    _ ≤ |‖p - q‖ - ‖p - r‖| * (‖p - q‖ + ‖p - r‖) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hnn
    _ ≤ ‖q - r‖ * (2 * D) := mul_le_mul h1 hsum hnn (norm_nonneg _)
    _ = 2 * D * ‖q - r‖ := by ring

-- Weighted telescoping with a moving comparator: if `A t ≤ D²`, `0 ≤ B t ≤ D²`, the weights `w`
-- are nonnegative and nondecreasing, and `A (t + 1) - B t ≤ d t` with `d t ≥ 0`, then
-- `∑_{t ≤ n} (A t - B t) w t ≤ w n (D² + ∑_{t < n} d t)`.
theorem sum_sub_mul_le {A B w d : ℕ → ℝ} {D : ℝ} (hA : ∀ t, A t ≤ D ^ 2)
    (hB : ∀ t, 0 ≤ B t) (hB' : ∀ t, B t ≤ D ^ 2) (hw : ∀ t, 0 ≤ w t)
    (hmono : ∀ t, w t ≤ w (t + 1)) (hAB : ∀ t, A (t + 1) - B t ≤ d t) (hd : ∀ t, 0 ≤ d t)
    (n : ℕ) :
    ∑ t ∈ range (n + 1), (A t - B t) * w t ≤ w n * (D ^ 2 + ∑ t ∈ range n, d t) := by
  have key : ∀ n, ∑ t ∈ range (n + 1), (A t - B t) * w t + B n * w n ≤
      w n * (D ^ 2 + ∑ t ∈ range n, d t) := by
    intro n
    induction n with
    | zero =>
        simp only [zero_add, sum_range_one, sum_range_zero, add_zero]
        nlinarith [mul_le_mul_of_nonneg_right (hA 0) (hw 0)]
    | succ n ih =>
        rw [sum_range_succ (fun t => (A t - B t) * w t) (n + 1), sum_range_succ d n]
        have hS : 0 ≤ ∑ t ∈ range n, d t := sum_nonneg fun t _ => hd t
        have h1 := mul_le_mul_of_nonneg_right (hAB n) (hw (n + 1))
        have h2 := mul_le_mul_of_nonneg_left (hmono n)
          (by linarith [hB' n] : 0 ≤ D ^ 2 + ∑ t ∈ range n, d t - B n)
        nlinarith [ih, h1, h2]
  have h := key n
  linarith [mul_nonneg (hB n) (hw n)]

-- With positive nonincreasing steps, the dynamic regret over `n + 1` rounds is at most
-- `(D² + 2 D ∑_{t < n} ‖u (t + 1) - u t‖) / (2 η n) + ∑_{t ≤ n} η t / 2 * G²`.
theorem dynamic_regret_le {K : Set E} {proj : E → E} (hprojK : ∀ y, proj y ∈ K)
    (hproj : ∀ y, ∀ z ∈ K, ‖proj y - z‖ ≤ ‖y - z‖) {D G : ℝ}
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) {f : ℕ → E → ℝ} {g : ℕ → E → E}
    (hsub : ∀ t, ∀ x ∈ K, ∀ y ∈ K, f t x + ⟪g t x, y - x⟫_ℝ ≤ f t y)
    (hG : ∀ t, ∀ x ∈ K, ‖g t x‖ ≤ G) {η : ℕ → ℝ} (hη : ∀ t, 0 < η t)
    (hmono : ∀ t, η (t + 1) ≤ η t) {x0 : E} (hx0 : x0 ∈ K) {u : ℕ → E} (hu : ∀ t, u t ∈ K)
    (n : ℕ) :
    ∑ t ∈ range (n + 1), (f t (ogdIterVarying proj g η x0 t) - f t (u t)) ≤
      (D ^ 2 + 2 * D * ∑ t ∈ range n, ‖u (t + 1) - u t‖) / (2 * η n) +
        ∑ t ∈ range (n + 1), η t / 2 * G ^ 2 := by
  have hxK : ∀ t, ogdIterVarying proj g η x0 t ∈ K := ogdIterVarying_mem hprojK g η hx0
  have hD0 : 0 ≤ D := le_trans (norm_nonneg _) (hD x0 hx0 x0 hx0)
  have hround : ∀ t, f t (ogdIterVarying proj g η x0 t) - f t (u t) ≤
      (‖ogdIterVarying proj g η x0 t - u t‖ ^ 2 -
          ‖ogdIterVarying proj g η x0 (t + 1) - u t‖ ^ 2) * (1 / (2 * η t)) +
        η t / 2 * G ^ 2 := by
    intro t
    have h := round_le hprojK hproj hsub hη hx0 hu t
    have hg : ‖g t (ogdIterVarying proj g η x0 t)‖ ^ 2 ≤ G ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hG t _ (hxK t)) 2
    have hηt := hη t
    have e : (‖ogdIterVarying proj g η x0 t - u t‖ ^ 2 -
          ‖ogdIterVarying proj g η x0 (t + 1) - u t‖ ^ 2) / (2 * η t) =
        (‖ogdIterVarying proj g η x0 t - u t‖ ^ 2 -
          ‖ogdIterVarying proj g η x0 (t + 1) - u t‖ ^ 2) * (1 / (2 * η t)) := by
      rw [mul_one_div]
    have hgη := mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ η t / 2)
    linarith
  have hT := sum_sub_mul_le (A := fun t => ‖ogdIterVarying proj g η x0 t - u t‖ ^ 2)
    (B := fun t => ‖ogdIterVarying proj g η x0 (t + 1) - u t‖ ^ 2)
    (w := fun t => 1 / (2 * η t)) (d := fun t => 2 * D * ‖u (t + 1) - u t‖) (D := D)
    (fun t => pow_le_pow_left₀ (norm_nonneg _) (hD _ (hxK t) _ (hu t)) 2)
    (fun t => by positivity)
    (fun t => pow_le_pow_left₀ (norm_nonneg _) (hD _ (hxK (t + 1)) _ (hu t)) 2)
    (fun t => by have := hη t; positivity)
    (fun t => one_div_le_one_div_of_le (by have := hη (t + 1); positivity)
      (by linarith [hmono t]))
    (fun t => sq_norm_sub_sub_sq_norm_sub_le (hD _ (hxK (t + 1)) _ (hu (t + 1)))
      (hD _ (hxK (t + 1)) _ (hu t)))
    (fun t => by positivity) n
  beta_reduce at hT
  have hsum := sum_le_sum fun t (_ : t ∈ range (n + 1)) => hround t
  rw [sum_add_distrib] at hsum
  have heq : 1 / (2 * η n) * (D ^ 2 + ∑ t ∈ range n, 2 * D * ‖u (t + 1) - u t‖) =
      (D ^ 2 + 2 * D * ∑ t ∈ range n, ‖u (t + 1) - u t‖) / (2 * η n) := by
    rw [← mul_sum]
    ring
  linarith

-- `∑_{t < T} 1 / √(t + 1) ≤ 2 √T - 1` for `T ≥ 1`.
theorem sum_one_div_sqrt_le {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ range T, (1 : ℝ) / Real.sqrt ((t : ℝ) + 1) ≤ 2 * Real.sqrt (T : ℝ) - 1 := by
  induction T, hT using Nat.le_induction with
  | base => norm_num
  | succ T hT ih =>
      rw [sum_range_succ]
      push_cast
      have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
      have hT1 : (0 : ℝ) < (T : ℝ) + 1 := by linarith
      have hsq1 : Real.sqrt ((T : ℝ) + 1) ^ 2 = (T : ℝ) + 1 := Real.sq_sqrt hT1.le
      have hsq0 : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT0
      have hpos1 : 0 < Real.sqrt ((T : ℝ) + 1) := Real.sqrt_pos.mpr hT1
      have hkey : (1 : ℝ) / Real.sqrt ((T : ℝ) + 1) ≤
          2 * (Real.sqrt ((T : ℝ) + 1) - Real.sqrt (T : ℝ)) := by
        rw [div_le_iff₀ hpos1]
        nlinarith [hsq0, hsq1, sq_nonneg (Real.sqrt (T : ℝ) - Real.sqrt ((T : ℝ) + 1)),
          Real.sqrt_nonneg (T : ℝ)]
      linarith

/-! ### Regret bounds -/

/-- **Zinkevich's regret bound for projected online gradient descent.** Let `K` be a set of
diameter at most `D` in a real inner product space (`‖x - y‖ ≤ D` for `x, y ∈ K`), let `proj`
take values in `K` with `‖proj y - z‖ ≤ ‖y - z‖` for every `y` and every `z ∈ K`, and let the
losses `f t` and the maps `g t` satisfy `f t x + ⟪g t x, y - x⟫ ≤ f t y` and `‖g t x‖ ≤ G` for
`x, y ∈ K`. Projected online gradient descent with steps `η t > 0` starts at `x 0 = x0 ∈ K` and
plays `x (t + 1) = proj (x t - η t • g t (x t))` (`ogdIterVarying`). For every comparator `u ∈ K`
and every `T ≥ 1`:

1. with the steps `η t = 1 / √(t + 1)`, the regret `∑_{t < T} (f t (x t) - f t u)` is at most
   `D² √T / 2 + (√T - 1/2) G²`;
2. if `D > 0` and `G > 0`, with the constant step `η t = D / (G √T)` the regret is at most
   `G D √T`.

Rounds are numbered from `t = 0`. Neither the convexity of the losses nor that of `K` is used.

Source's version: Theorem 1 states item 1 with the rounds numbered from `1` and the steps
`t^(-1/2)`, for a nonempty, closed, bounded and convex feasible set in `ℝⁿ`, its Euclidean
projection and differentiable convex costs. Item 2, the constant step that balances the two terms
of the same analysis, is derived here.

Source: M. Zinkevich, "Online Convex Programming and Generalized Infinitesimal Gradient Ascent",
Proceedings of the Twentieth International Conference on Machine Learning (ICML), 2003, Section 2,
Algorithm 1 and Theorem 1 (the author's copy of the proceedings paper, the version read). -/
theorem ogd_regret_diameter_gradient {K : Set E} {proj : E → E} (hprojK : ∀ y, proj y ∈ K)
    (hproj : ∀ y, ∀ z ∈ K, ‖proj y - z‖ ≤ ‖y - z‖) {D G : ℝ}
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) {f : ℕ → E → ℝ} {g : ℕ → E → E}
    (hsub : ∀ t, ∀ x ∈ K, ∀ y ∈ K, f t x + ⟪g t x, y - x⟫_ℝ ≤ f t y)
    (hG : ∀ t, ∀ x ∈ K, ‖g t x‖ ≤ G) {x0 u : E} (hx0 : x0 ∈ K) (hu : u ∈ K) {T : ℕ}
    (hT : 1 ≤ T) :
    ∑ t ∈ range T,
        (f t (ogdIterVarying proj g (fun t => 1 / Real.sqrt ((t : ℝ) + 1)) x0 t) - f t u) ≤
        D ^ 2 * Real.sqrt T / 2 + (Real.sqrt T - 1 / 2) * G ^ 2 ∧
      (0 < D → 0 < G →
        ∑ t ∈ range T,
            (f t (ogdIterVarying proj g (fun _ => D / (G * Real.sqrt T)) x0 t) - f t u) ≤
          G * D * Real.sqrt T) := by
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  have hconst : ∑ t ∈ range n, ‖(fun _ : ℕ => u) (t + 1) - (fun _ : ℕ => u) t‖ = 0 := by simp
  have hs : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
  refine ⟨?_, fun hDpos hGpos => ?_⟩
  · have h := dynamic_regret_le hprojK hproj hD hsub hG
      (η := fun t => 1 / Real.sqrt ((t : ℝ) + 1)) (fun t => by positivity)
      (fun t => one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by push_cast; linarith))) hx0 (u := fun _ => u) (fun _ => hu) n
    rw [hconst] at h
    have hsum := sum_one_div_sqrt_le (T := n + 1) (by omega)
    have e1 : ∑ t ∈ range (n + 1), 1 / Real.sqrt ((t : ℝ) + 1) / 2 * G ^ 2 =
        G ^ 2 / 2 * ∑ t ∈ range (n + 1), (1 : ℝ) / Real.sqrt ((t : ℝ) + 1) := by
      rw [mul_sum]
      exact sum_congr rfl fun t _ => by ring
    have e2 : (D ^ 2 + 2 * D * 0) / (2 * (1 / Real.sqrt ((n : ℝ) + 1))) =
        D ^ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) / 2 := by
      rw [hcast]
      have := Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)
      field_simp
      ring
    rw [e1, e2] at h
    nlinarith [mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ G ^ 2 / 2)]
  · obtain ⟨s, hs_def⟩ : ∃ s, s = Real.sqrt ((n + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
    rw [← hs_def]
    have hs' : 0 < s := hs_def ▸ hs
    have hs2' : s ^ 2 = ((n + 1 : ℕ) : ℝ) := hs_def ▸ hs2
    have hc : 0 < D / (G * s) := by positivity
    have h := dynamic_regret_le hprojK hproj hD hsub hG (η := fun _ => D / (G * s))
      (fun _ => hc) (fun _ => le_rfl) hx0 (u := fun _ => u) (fun _ => hu) n
    rw [hconst, sum_const, card_range, nsmul_eq_mul] at h
    have e : (D ^ 2 + 2 * D * 0) / (2 * (D / (G * s))) +
        ((n + 1 : ℕ) : ℝ) * (D / (G * s) / 2 * G ^ 2) = G * D * s := by
      rw [← hs2']
      field_simp
      ring
    linarith

/-- **Dynamic regret of online gradient descent in terms of comparator path length.** In the
setting of `ogd_regret_diameter_gradient` (`K` of diameter at most `D`, `proj` with values in `K`
and `‖proj y - z‖ ≤ ‖y - z‖` for `z ∈ K`, `f t x + ⟪g t x, y - x⟫ ≤ f t y` and `‖g t x‖ ≤ G` for
`x, y ∈ K`, and the iterates `x t` of projected online gradient descent from `x0 ∈ K`), let
`u 0, u 1, …` be comparators in `K`, let `T ≥ 1`, and let the path length
`∑_{t < T - 1} ‖u (t + 1) - u t‖` be at most `L`. The dynamic regret is
`∑_{t < T} (f t (x t) - f t (u t))`.

1. With a fixed step `η > 0`, the dynamic regret is at most `(D² + 2 D L) / (2 η) + T η G² / 2`,
   and hence at most `7 D² / (4 η) + L D / η + T η G² / 2`.
2. If `L ≥ 1`, then for every `c > 0` the step `η = c √(L / T)` gives a dynamic regret of at most
   `((D² + 2 D) / (2 c) + c G² / 2) √(T L)`, a constant times `√(T L)` for fixed `D`, `G` and
   `c`. This applies to `L = P_T + 1`, where `P_T` is the path length.
3. If `D > 0` and `G > 0`: the constant step `η = D / (G √T)` gives at most `G (D + L) √T`, the
   step `η = √(D² + 2 D L) / (G √T)` at most `G √(T (D² + 2 D L))`, and the steps
   `η t = D / (G √(t + 1))` at most `(3/2 D + L) G √T`.

Rounds are numbered from `t = 0`. Neither the convexity of the losses nor that of `K` is used.

Source's version: Theorem 2 of Zinkevich states the second bound of item 1, for a fixed step, as a
bound on the dynamic regret against every comparator sequence of path length at most `L`, for a
nonempty, closed, bounded and convex feasible set in `ℝⁿ`, its Euclidean projection and
differentiable convex costs. Theorem 10.1 of Hazan states item 2 as `O(√(T P))` for a step
`η ≈ √(P / T)`, where `P` is the path length plus one. The first bound of item 1 and the constants
of item 3 are derived here.

Source: M. Zinkevich, "Online Convex Programming and Generalized Infinitesimal Gradient Ascent",
Proceedings of the Twentieth International Conference on Machine Learning (ICML), 2003,
Definitions 6 and 7 and Theorem 2 (the author's copy of the proceedings paper, the version read);
E. Hazan, *Introduction to Online Convex Optimization*, 2nd edition, MIT Press, 2022; numbering of
arXiv:1909.05207v3 (the version read): Section 10.1 and Theorem 10.1. -/
theorem ogd_dynamic_regret_path_length {K : Set E} {proj : E → E} (hprojK : ∀ y, proj y ∈ K)
    (hproj : ∀ y, ∀ z ∈ K, ‖proj y - z‖ ≤ ‖y - z‖) {D G : ℝ}
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) {f : ℕ → E → ℝ} {g : ℕ → E → E}
    (hsub : ∀ t, ∀ x ∈ K, ∀ y ∈ K, f t x + ⟪g t x, y - x⟫_ℝ ≤ f t y)
    (hG : ∀ t, ∀ x ∈ K, ‖g t x‖ ≤ G) {x0 : E} (hx0 : x0 ∈ K) {u : ℕ → E} (hu : ∀ t, u t ∈ K)
    {T : ℕ} (hT : 1 ≤ T) {L : ℝ} (hL : ∑ t ∈ range (T - 1), ‖u (t + 1) - u t‖ ≤ L) :
    (∀ η, 0 < η →
      ∑ t ∈ range T, (f t (ogdIterVarying proj g (fun _ => η) x0 t) - f t (u t)) ≤
          (D ^ 2 + 2 * D * L) / (2 * η) + T * η * G ^ 2 / 2 ∧
        ∑ t ∈ range T, (f t (ogdIterVarying proj g (fun _ => η) x0 t) - f t (u t)) ≤
          7 * D ^ 2 / (4 * η) + L * D / η + T * η * G ^ 2 / 2) ∧
    (1 ≤ L → ∀ c, 0 < c →
      ∑ t ∈ range T,
          (f t (ogdIterVarying proj g (fun _ => c * Real.sqrt (L / T)) x0 t) - f t (u t)) ≤
        ((D ^ 2 + 2 * D) / (2 * c) + c * G ^ 2 / 2) * Real.sqrt (T * L)) ∧
    (0 < D → 0 < G →
      ∑ t ∈ range T,
          (f t (ogdIterVarying proj g (fun _ => D / (G * Real.sqrt T)) x0 t) - f t (u t)) ≤
        G * (D + L) * Real.sqrt T ∧
      ∑ t ∈ range T, (f t (ogdIterVarying proj g
          (fun _ => Real.sqrt (D ^ 2 + 2 * D * L) / (G * Real.sqrt T)) x0 t) - f t (u t)) ≤
        G * Real.sqrt (T * (D ^ 2 + 2 * D * L)) ∧
      ∑ t ∈ range T, (f t (ogdIterVarying proj g
          (fun t => D / (G * Real.sqrt ((t : ℝ) + 1))) x0 t) - f t (u t)) ≤
        (3 / 2 * D + L) * G * Real.sqrt T) := by
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hL
  have hD0 : 0 ≤ D := le_trans (norm_nonneg _) (hD x0 hx0 x0 hx0)
  have hP0 : 0 ≤ ∑ t ∈ range n, ‖u (t + 1) - u t‖ := sum_nonneg fun t _ => norm_nonneg _
  have hL0 : 0 ≤ L := hP0.trans hL
  have hnum : D ^ 2 + 2 * D * ∑ t ∈ range n, ‖u (t + 1) - u t‖ ≤ D ^ 2 + 2 * D * L := by
    nlinarith
  obtain ⟨s, hs_def⟩ : ∃ s, s = Real.sqrt ((n + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hs : 0 < s := hs_def ▸ Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = ((n + 1 : ℕ) : ℝ) := hs_def ▸ Real.sq_sqrt (by positivity)
  rw [← hs_def]
  -- the fixed-step bound
  have core : ∀ η, 0 < η →
      ∑ t ∈ range (n + 1), (f t (ogdIterVarying proj g (fun _ => η) x0 t) - f t (u t)) ≤
        (D ^ 2 + 2 * D * L) / (2 * η) + ((n + 1 : ℕ) : ℝ) * η * G ^ 2 / 2 := by
    intro η hη
    have h := dynamic_regret_le hprojK hproj hD hsub hG (η := fun _ => η) (fun _ => hη)
      (fun _ => le_rfl) hx0 hu n
    rw [sum_const, card_range, nsmul_eq_mul] at h
    have h1 : (D ^ 2 + 2 * D * ∑ t ∈ range n, ‖u (t + 1) - u t‖) / (2 * η) ≤
        (D ^ 2 + 2 * D * L) / (2 * η) := div_le_div_of_nonneg_right hnum (by positivity)
    have h2 : ((n + 1 : ℕ) : ℝ) * (η / 2 * G ^ 2) = ((n + 1 : ℕ) : ℝ) * η * G ^ 2 / 2 := by ring
    linarith
  refine ⟨fun η hη => ⟨core η hη, ?_⟩, fun hL1 c hc => ?_, fun hDpos hGpos => ⟨?_, ?_, ?_⟩⟩
  · -- item 1, Zinkevich's form
    have h := core η hη
    have e : 7 * D ^ 2 / (4 * η) + L * D / η - (D ^ 2 + 2 * D * L) / (2 * η) =
        5 * D ^ 2 / (4 * η) := by
      field_simp
      ring
    have : 0 ≤ 5 * D ^ 2 / (4 * η) := by positivity
    linarith
  · -- item 2
    have hLpos : 0 < L := by linarith
    obtain ⟨a, ha_def⟩ : ∃ a, a = Real.sqrt L := ⟨_, rfl⟩
    have ha : 0 < a := ha_def ▸ Real.sqrt_pos.mpr hLpos
    have ha2 : a ^ 2 = L := ha_def ▸ Real.sq_sqrt hLpos.le
    have hdiv : Real.sqrt (L / ((n + 1 : ℕ) : ℝ)) = a / s := by
      rw [Real.sqrt_div hLpos.le, ← ha_def, ← hs_def]
    have hmul : Real.sqrt (((n + 1 : ℕ) : ℝ) * L) = s * a := by
      rw [Real.sqrt_mul (by positivity), ← ha_def, ← hs_def]
    rw [hdiv, hmul]
    have hη : 0 < c * (a / s) := by positivity
    have h := core _ hη
    have hnum' : D ^ 2 + 2 * D * L ≤ (D ^ 2 + 2 * D) * L := by nlinarith
    have h1 : (D ^ 2 + 2 * D * L) / (2 * (c * (a / s))) ≤
        (D ^ 2 + 2 * D) * L / (2 * (c * (a / s))) := div_le_div_of_nonneg_right hnum'
      (by positivity)
    have e : (D ^ 2 + 2 * D) * L / (2 * (c * (a / s))) +
        ((n + 1 : ℕ) : ℝ) * (c * (a / s)) * G ^ 2 / 2 =
        ((D ^ 2 + 2 * D) / (2 * c) + c * G ^ 2 / 2) * (s * a) := by
      rw [← ha2, ← hs2]
      field_simp
    linarith
  · -- item 3, the constant step `D / (G √T)`
    have hη : 0 < D / (G * s) := by positivity
    have h := core _ hη
    have e : (D ^ 2 + 2 * D * L) / (2 * (D / (G * s))) +
        ((n + 1 : ℕ) : ℝ) * (D / (G * s)) * G ^ 2 / 2 = G * (D + L) * s := by
      rw [← hs2]
      field_simp
      ring
    linarith
  · -- item 3, the step `√(D² + 2 D L) / (G √T)`
    obtain ⟨q, hq_def⟩ : ∃ q, q = Real.sqrt (D ^ 2 + 2 * D * L) := ⟨_, rfl⟩
    have hq0 : 0 < D ^ 2 + 2 * D * L := by positivity
    have hq : 0 < q := hq_def ▸ Real.sqrt_pos.mpr hq0
    have hq2 : q ^ 2 = D ^ 2 + 2 * D * L := hq_def ▸ Real.sq_sqrt hq0.le
    have hmul : Real.sqrt (((n + 1 : ℕ) : ℝ) * (D ^ 2 + 2 * D * L)) = s * q := by
      rw [Real.sqrt_mul (by positivity), ← hq_def, ← hs_def]
    rw [← hq_def, hmul]
    have hη : 0 < q / (G * s) := by positivity
    have h := core _ hη
    have e : (D ^ 2 + 2 * D * L) / (2 * (q / (G * s))) +
        ((n + 1 : ℕ) : ℝ) * (q / (G * s)) * G ^ 2 / 2 = G * (s * q) := by
      rw [← hq2, ← hs2]
      field_simp
      ring
    linarith
  · -- item 3, the steps `D / (G √(t + 1))`
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
    have hsn : Real.sqrt ((n : ℝ) + 1) = s := by rw [← hcast, hs_def]
    have hpos : ∀ t : ℕ, 0 < D / (G * Real.sqrt ((t : ℝ) + 1)) := fun t => by positivity
    have h := dynamic_regret_le hprojK hproj hD hsub hG
      (η := fun t => D / (G * Real.sqrt ((t : ℝ) + 1))) hpos
      (fun t => div_le_div_of_nonneg_left hDpos.le (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by push_cast; linarith)) hGpos.le))
      hx0 hu n
    beta_reduce at h
    have e1 : ∀ t : ℕ, D / (G * Real.sqrt ((t : ℝ) + 1)) / 2 * G ^ 2 =
        D * G / 2 * (1 / Real.sqrt ((t : ℝ) + 1)) := fun t => by
      have := Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (t : ℝ) + 1)
      field_simp
    rw [sum_congr rfl fun t _ => e1 t, ← mul_sum, hsn] at h
    have hsum := ogd_inv_sqrt_sum_le (n + 1)
    rw [← hs_def] at hsum
    have h1 : (D ^ 2 + 2 * D * ∑ t ∈ range n, ‖u (t + 1) - u t‖) / (2 * (D / (G * s))) ≤
        (D ^ 2 + 2 * D * L) / (2 * (D / (G * s))) := div_le_div_of_nonneg_right hnum
      (by positivity)
    have e2 : (D ^ 2 + 2 * D * L) / (2 * (D / (G * s))) = G * s * (D / 2 + L) := by
      field_simp
    have h2 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ D * G / 2)
    nlinarith

end Cslib.MachineLearning.OnlineGradientDescentRegretBounds
