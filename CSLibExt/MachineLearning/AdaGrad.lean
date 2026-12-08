/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OnlineGradientDescentAnytime
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Set.Defs
import MathlibExt.Analysis.Series.AdaptiveSquareRootSum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regret of AdaGrad-Norm and of diagonal AdaGrad

In online convex optimization a learner plays a point `x t` of a feasible set `K` in each round
`t = 0, 1, …`, then the loss `f t` is revealed through a subgradient map `g t`, with
`f t x + ⟪g t x, y - x⟫ ≤ f t y` for `x, y ∈ K`. AdaGrad-Norm is projected online gradient descent
whose step `γ / √S_t` divides by the square root of `S_t = ε + ∑_{s ≤ t} ‖g s (x s)‖²`, the sum of
the squared subgradient norms seen so far; diagonal AdaGrad on a box takes such a step in each
coordinate separately, with the squares of that coordinate, and clamps each coordinate to its
interval. On a feasible set of diameter at most `D`, with `γ = D / √2`, AdaGrad-Norm has regret
at most `√2 D √(ε + ∑_{t < T} ‖g t (x t)‖²) - (D / √2) √ε`, and diagonal AdaGrad on a box with
sides at most `D` has regret at most `√2 D ∑_i √(ε + ∑_{t < T} g t (x t) i ²) - (D / √2) |I| √ε`.

## Main definitions

* `adagradNormIter`: the iterates of AdaGrad-Norm.
* `diagonalAdaGradIter`: the iterates of diagonal AdaGrad on a box.

## Main results

* `adagradNorm_regret_le`: the regret of AdaGrad-Norm, and `√2 G D √T` for subgradients bounded
  by `G` and `ε = 0`.
* `diagonalAdaGrad_regret_le`: the regret of diagonal AdaGrad on a box, and the dense bound
  `√2 D √(|I| ∑_i ∑_t g t (x t) i ²)` for `ε = 0`.

## Implementation notes

Rounds count from `t = 0`. A projection onto `K` is a map `proj : E → E` with values in `K` and
`‖proj y - z‖ ≤ ‖y - z‖` for every `y` and every `z ∈ K`, as in the protocol of projected online
gradient descent; it need not be `1`-Lipschitz. The step `γ / √S_t` is `0` when `S_t = 0`, with
`x / 0` read as `0`; then every subgradient seen so far is `0` and the step does not move the
point. Both theorems rest on `sum_inner_le_of_adaptive_steps`, the bound for adaptive
projected gradient steps on given points and gradient vectors, applied to AdaGrad-Norm and to
each coordinate of diagonal AdaGrad. Its per-round inequality is the library's
`ogd_descent_step` for the identity map, followed by the projection inequality; the weighted
distance differences telescope by `ogd_telescope_le`, since the weights `√S_t / (2γ)` do not
decrease; and the sum of the `‖c t‖² / √S_t` is bounded by `Real.sum_div_sqrt_prefix_le`.

## References

* F. Orabona, *A Modern Introduction to Online Learning*, lecture notes,
  [arXiv:1912.13213v10](https://arxiv.org/abs/1912.13213v10), Section 4.2.1, Theorem 4.14, and
  Section 4.2.4, Algorithm 4.1 and Theorem 4.32, with equation (4.5).
* R. Ward, X. Wu and L. Bottou, *AdaGrad stepsizes: sharp convergence over nonconvex landscapes*,
  Journal of Machine Learning Research 21 (2020) 1–30 (the version read: arXiv:1806.01811v8),
  Section 1.1, which names AdaGrad-Norm.
* J. Duchi, E. Hazan and Y. Singer, *Adaptive subgradient methods for online learning and
  stochastic optimization*, Journal of Machine Learning Research 12 (2011) 2121–2159, Theorem 5
  and Corollary 6.
* E. Hazan, *Introduction to Online Convex Optimization*, 2nd ed., MIT Press, 2022; numbering of
  arXiv:1909.05207v3 (the version read): Section 5.6.
-/

@[expose] public section

open Finset
open scoped InnerProductSpace

namespace Cslib.MachineLearning.AdaGrad

open Cslib.MachineLearning.OnlineGradientDescentAnytime (ogd_descent_step ogd_telescope_le)

/-! ### Adaptive steps on a given sequence -/

section Steps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- The bound for adaptive projected gradient steps on given points `x t` and gradient vectors
-- `c t`: if every point is within distance `D` of `u` and each step is at least as close to `u`
-- as the gradient step `x t - (γ / √S_t) • c t` it projects, with `S_t = ε + ∑_{s ≤ t} ‖c s‖²`,
-- then `∑_{t < T} ⟪c t, x t - u⟫ ≤ (D² / (2γ) + γ) √(ε + ∑_{t < T} ‖c t‖²) - γ √ε`. Orabona's
-- Section 4.2.1 gives the bound `D² / (2 η_T) + (1/2) ∑_t η_t ‖g_t‖²` for nonincreasing steps and
-- its value for the steps (4.3), equation (4.4).
theorem sum_inner_le_of_adaptive_steps (x c : ℕ → E) (u : E) {γ ε D : ℝ} (hγ : 0 < γ)
    (hε : 0 ≤ ε) (hD : ∀ t, ‖x t - u‖ ≤ D)
    (hstep : ∀ t, ‖x (t + 1) - u‖ ≤
      ‖x t - (γ / √(ε + ∑ s ∈ range (t + 1), ‖c s‖ ^ 2)) • c t - u‖) (T : ℕ) :
    ∑ t ∈ range T, ⟪c t, x t - u⟫_ℝ ≤
      (D ^ 2 / (2 * γ) + γ) * √(ε + ∑ t ∈ range T, ‖c t‖ ^ 2) - γ * √ε := by
  set S : ℕ → ℝ := fun t => ε + ∑ s ∈ range (t + 1), ‖c s‖ ^ 2 with hS
  have hS0 (t : ℕ) : 0 ≤ S t := add_nonneg hε (sum_nonneg fun s _ => sq_nonneg _)
  have hSmono (t : ℕ) : S t ≤ S (t + 1) := by
    simp only [hS, sum_range_succ (n := t + 1)]
    linarith [sq_nonneg ‖c (t + 1)‖]
  set w : ℕ → ℝ := fun t => √(S t) / (2 * γ) with hw
  set a : ℕ → ℝ := fun t => ‖x t - u‖ ^ 2 with ha
  -- one round: the descent step for the identity map, then the projection inequality
  have hround (t : ℕ) :
      ⟪c t, x t - u⟫_ℝ ≤ (a t - a (t + 1)) * w t + γ / 2 * (‖c t‖ ^ 2 / √(S t)) := by
    rcases (hS0 t).lt_or_eq with hpos | hzero
    · have hsq : 0 < √(S t) := Real.sqrt_pos.mpr hpos
      have hηpos : 0 < γ / √(S t) := div_pos hγ hsq
      have hd := ogd_descent_step id LipschitzWith.id (x t) u (c t) rfl (γ / √(S t)) hηpos
      have hnext : a (t + 1) ≤ ‖x t - (γ / √(S t)) • c t - u‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hstep t) 2
      simp only [id] at hd
      calc ⟪c t, x t - u⟫_ℝ
          ≤ (a t - ‖x t - (γ / √(S t)) • c t - u‖ ^ 2) / (2 * (γ / √(S t))) +
              γ / √(S t) / 2 * ‖c t‖ ^ 2 := hd
        _ ≤ (a t - a (t + 1)) / (2 * (γ / √(S t))) + γ / √(S t) / 2 * ‖c t‖ ^ 2 := by
            gcongr
        _ = (a t - a (t + 1)) * w t + γ / 2 * (‖c t‖ ^ 2 / √(S t)) := by
            simp only [hw]
            field_simp
    · have hle : ‖c t‖ ^ 2 ≤ S t - ε := by
        simp only [hS, sum_range_succ]
        linarith [sum_nonneg fun s (_ : s ∈ range t) => sq_nonneg ‖c s‖]
      have hc : c t = 0 := by
        have h0 : ‖c t‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
        simpa using h0
      simp [hc, ← hzero, hw]
  have hsum : ∑ t ∈ range T, ⟪c t, x t - u⟫_ℝ ≤
      ∑ t ∈ range T, (a t - a (t + 1)) * w t +
        γ / 2 * ∑ t ∈ range T, ‖c t‖ ^ 2 / √(S t) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun t _ => hround t
  have htel := Real.sum_div_sqrt_prefix_le (fun t => ‖c t‖ ^ 2) (fun t => sq_nonneg _) hε T
  have hsε : 0 ≤ √ε := Real.sqrt_nonneg ε
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp only [range_zero, sum_empty, add_zero]
    have : 0 ≤ D ^ 2 / (2 * γ) * √ε := by positivity
    linarith
  · have hw0 (t : ℕ) : 0 ≤ w t := div_nonneg (Real.sqrt_nonneg _) (by positivity)
    have hwmono (t : ℕ) : w t ≤ w (t + 1) :=
      div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hSmono t)) (by positivity)
    have haD (t : ℕ) : a t ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hD t) 2
    have h1 := ogd_telescope_le a w D T hT haD hw0 hwmono
    have hwT : w (T - 1) = √(ε + ∑ t ∈ range T, ‖c t‖ ^ 2) / (2 * γ) := by
      simp only [hw, hS, Nat.sub_add_cancel hT]
    have haT : 0 ≤ a T := sq_nonneg _
    have hprod : (D ^ 2 - a T) * w (T - 1) ≤ D ^ 2 * w (T - 1) := by
      nlinarith [hw0 (T - 1)]
    rw [hwT] at hprod h1
    have htel' : ∑ t ∈ range T, ‖c t‖ ^ 2 / √(S t) ≤
        2 * (√(ε + ∑ t ∈ range T, ‖c t‖ ^ 2) - √ε) := htel
    have hγ2 : 0 ≤ γ / 2 := by positivity
    have h2 := mul_le_mul_of_nonneg_left htel' hγ2
    calc ∑ t ∈ range T, ⟪c t, x t - u⟫_ℝ
        ≤ D ^ 2 * (√(ε + ∑ t ∈ range T, ‖c t‖ ^ 2) / (2 * γ)) +
            γ / 2 * (2 * (√(ε + ∑ t ∈ range T, ‖c t‖ ^ 2) - √ε)) := by linarith
      _ = (D ^ 2 / (2 * γ) + γ) * √(ε + ∑ t ∈ range T, ‖c t‖ ^ 2) - γ * √ε := by
          field_simp
          ring

end Steps

/-! ### AdaGrad-Norm -/

section Norm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- The state of AdaGrad-Norm before round `t`: the point `x t` and the sum
-- `∑_{s < t} ‖g s (x s)‖²` of the squared subgradient norms of the earlier rounds.
noncomputable def adagradNormState (proj : E → E) (g : ℕ → E → E) (γ ε : ℝ) (x0 : E) :
    ℕ → E × ℝ
  | 0 => (x0, 0)
  | t + 1 =>
    let p := adagradNormState proj g γ ε x0 t
    let A := p.2 + ‖g t p.1‖ ^ 2
    (proj (p.1 - (γ / √(ε + A)) • g t p.1), A)

/-- **AdaGrad-Norm.** For a map `proj : E → E`, subgradient maps `g t : E → E`, a step scale `γ`,
an offset `ε` and a starting point `x0`, the iterates of AdaGrad-Norm are `x 0 = x0` and
`x (t + 1) = proj (x t - (γ / √S_t) • g t (x t))`, where
`S_t = ε + ∑_{s ≤ t} ‖g s (x s)‖²` is the offset plus the squared norms of the subgradients
observed up to round `t`; the step is `0` when `S_t ≤ 0`, with `x / 0` and the square root of a
negative number read as `0`. This is projected online gradient descent with the adaptive steps
`η_t = γ / √S_t`.

Source: introduced here, for the AdaGrad-Norm of R. Ward, X. Wu and L. Bottou, "AdaGrad stepsizes:
sharp convergence over nonconvex landscapes", Journal of Machine Learning Research 21 (2020) 1–30
(the version read: arXiv:1806.01811v8), Section 1.1, which is stated there without a projection,
for stochastic gradients `G(x_j)`, with the step `η / b_{j+1}` where `b_{j+1}² = b_j² + ‖G(x_j)‖²`
and `b_0 > 0`, and for the projected online subgradient descent with the steps
`√2 D / (2 √(∑_{i ≤ t} ‖g_i‖²))` of F. Orabona, *A Modern Introduction to Online Learning*,
arXiv:1912.13213v10 (the version read), Section 4.2.1, Theorem 4.14, which does not update on
rounds with a zero subgradient. -/
noncomputable def adagradNormIter (proj : E → E) (g : ℕ → E → E) (γ ε : ℝ) (x0 : E) (t : ℕ) :
    E :=
  (adagradNormState proj g γ ε x0 t).1

variable {proj : E → E} {g : ℕ → E → E} {γ ε : ℝ} {x0 : E}

-- The second component of the state is the sum of the squared subgradient norms so far.
theorem adagradNormState_snd (t : ℕ) :
    (adagradNormState proj g γ ε x0 t).2 =
      ∑ s ∈ range t, ‖g s (adagradNormIter proj g γ ε x0 s)‖ ^ 2 := by
  induction t with
  | zero => simp [adagradNormState]
  | succ t ih =>
    rw [sum_range_succ, ← ih]
    rfl

-- AdaGrad-Norm starts at `x0`.
theorem adagradNormIter_zero : adagradNormIter proj g γ ε x0 0 = x0 := rfl

-- The update of AdaGrad-Norm, with the sum `S_t` written out.
theorem adagradNormIter_succ (t : ℕ) :
    adagradNormIter proj g γ ε x0 (t + 1) =
      proj (adagradNormIter proj g γ ε x0 t -
        (γ / √(ε + ∑ s ∈ range (t + 1), ‖g s (adagradNormIter proj g γ ε x0 s)‖ ^ 2)) •
          g t (adagradNormIter proj g γ ε x0 t)) := by
  rw [sum_range_succ, ← adagradNormState_snd]
  rfl

/-- **AdaGrad-Norm regret.** Let `K` be a set in a real inner product space with diameter at most
`D > 0`, let `proj : E → E` take values in `K` with `‖proj y - z‖ ≤ ‖y - z‖` for every `y` and
every `z ∈ K`, and let the losses `f t` have subgradient maps `g t` on `K`:
`f t x + ⟪g t x, y - x⟫ ≤ f t y` for `x, y ∈ K`. Run AdaGrad-Norm (`adagradNormIter`) from
`x0 ∈ K` with offset `ε ≥ 0` and step scale `γ = D / √2`, producing the points `x t`. Then for
every `u ∈ K` and every `T`:

1. the regret `∑_{t < T} (f t (x t) - f t u)` is at most
   `√2 D √(ε + ∑_{t < T} ‖g t (x t)‖²) - (D / √2) √ε`;
2. if `ε = 0` and `‖g t x‖ ≤ G` for every round `t` and every `x ∈ K`, the regret is at most
   `√2 G D √T`.

Source's version: Orabona's Theorem 4.14 is the case `ε = 0` of part 1, for a closed nonempty
convex set of diameter `D` in `ℝ^d` with the Euclidean projection, convex losses subdifferentiable
on it, rounds `t = 1, …, T`, and steps that skip the rounds with a zero subgradient, which here
have a zero step. Here `K` is any set with a map `proj` as above, the losses enter only through
the subgradient inequality on `K`, and the offset `ε`, the term `- (D / √2) √ε` and part 2 are
derived here.

Source: F. Orabona, *A Modern Introduction to Online Learning*, lecture notes,
arXiv:1912.13213v10 (the version read), Section 4.2.1, Theorem 4.14. -/
theorem adagradNorm_regret_le {K : Set E} (hprojK : ∀ y, proj y ∈ K)
    (hproj : ∀ y, ∀ z ∈ K, ‖proj y - z‖ ≤ ‖y - z‖) {f : ℕ → E → ℝ}
    (hsub : ∀ t, ∀ x ∈ K, ∀ y ∈ K, f t x + ⟪g t x, y - x⟫_ℝ ≤ f t y) {D : ℝ} (hD : 0 < D)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (hε : 0 ≤ ε) (hx0 : x0 ∈ K) {u : E} (hu : u ∈ K)
    (T : ℕ) :
    ∑ t ∈ range T, (f t (adagradNormIter proj g (D / √2) ε x0 t) - f t u) ≤
        √2 * D * √(ε + ∑ t ∈ range T, ‖g t (adagradNormIter proj g (D / √2) ε x0 t)‖ ^ 2) -
          D / √2 * √ε ∧
      ∀ G : ℝ, (∀ t, ∀ x ∈ K, ‖g t x‖ ≤ G) →
        ∑ t ∈ range T, (f t (adagradNormIter proj g (D / √2) 0 x0 t) - f t u) ≤
          √2 * G * D * √T := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  -- the bound for any offset `ε' ≥ 0`
  have main (ε' : ℝ) (hε' : 0 ≤ ε') :
      ∑ t ∈ range T, (f t (adagradNormIter proj g (D / √2) ε' x0 t) - f t u) ≤
        √2 * D * √(ε' + ∑ t ∈ range T, ‖g t (adagradNormIter proj g (D / √2) ε' x0 t)‖ ^ 2) -
          D / √2 * √ε' := by
    set x := adagradNormIter proj g (D / √2) ε' x0 with hx
    have hK (t : ℕ) : x t ∈ K := by
      cases t with
      | zero => exact hx0
      | succ t => rw [hx, adagradNormIter_succ]; exact hprojK _
    have hlin (t : ℕ) : f t (x t) - f t u ≤ ⟪g t (x t), x t - u⟫_ℝ := by
      have h := hsub t (x t) (hK t) u hu
      have hneg : ⟪g t (x t), u - x t⟫_ℝ = -⟪g t (x t), x t - u⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      linarith
    have hsteps := sum_inner_le_of_adaptive_steps x (fun t => g t (x t)) u
      (div_pos hD h2) hε' (fun t => hdiam _ (hK t) u hu)
      (fun t => by rw [hx, adagradNormIter_succ]; exact hproj _ u hu) T
    have hcoef : D ^ 2 / (2 * (D / √2)) + D / √2 = √2 * D := by
      field_simp
      nlinarith [h22]
    rw [hcoef] at hsteps
    exact (sum_le_sum fun t _ => hlin t).trans hsteps
  refine ⟨main ε hε, fun G hG => ?_⟩
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 x0 hx0)
  set x := adagradNormIter proj g (D / √2) 0 x0 with hx
  have hK (t : ℕ) : x t ∈ K := by
    cases t with
    | zero => exact hx0
    | succ t => rw [hx, adagradNormIter_succ]; exact hprojK _
  have hsumG : ∑ t ∈ range T, ‖g t (x t)‖ ^ 2 ≤ T * G ^ 2 := by
    have := sum_le_sum fun t (_ : t ∈ range T) =>
      pow_le_pow_left₀ (norm_nonneg _) (hG t (x t) (hK t)) 2
    simpa using this
  have hsqrt : √(0 + ∑ t ∈ range T, ‖g t (x t)‖ ^ 2) ≤ G * √T := by
    rw [zero_add]
    calc √(∑ t ∈ range T, ‖g t (x t)‖ ^ 2) ≤ √(T * G ^ 2) := Real.sqrt_le_sqrt hsumG
      _ = G * √T := by
          rw [Real.sqrt_mul (Nat.cast_nonneg T), Real.sqrt_sq hG0, mul_comm]
  have h := main 0 le_rfl
  rw [Real.sqrt_zero, mul_zero, sub_zero] at h
  calc ∑ t ∈ range T, (f t (x t) - f t u) ≤ √2 * D * √(0 + ∑ t ∈ range T, ‖g t (x t)‖ ^ 2) := h
    _ ≤ √2 * D * (G * √T) := mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = √2 * G * D * √T := by ring

end Norm

/-! ### Diagonal AdaGrad on a box -/

section Diagonal

variable {I : Type*}

-- The state of diagonal AdaGrad before round `t`: the point `x t` and, for each coordinate `i`,
-- the sum `∑_{s < t} g s (x s) i ²` of the squared subgradient coordinates of the earlier rounds.
noncomputable def diagonalAdaGradState (l r : I → ℝ) (g : ℕ → (I → ℝ) → I → ℝ) (γ ε : ℝ)
    (x0 : I → ℝ) : ℕ → (I → ℝ) × (I → ℝ)
  | 0 => (x0, 0)
  | t + 1 =>
    let p := diagonalAdaGradState l r g γ ε x0 t
    let A : I → ℝ := fun i => p.2 i + g t p.1 i ^ 2
    (fun i => max (l i) (min (r i) (p.1 i - γ * g t p.1 i / √(ε + A i))), A)

/-- **Diagonal AdaGrad on a box.** For lower and upper ends `l i` and `r i` of the box
`∏_i [l i, r i]` in `ℝ^I`, subgradient maps `g t`, a step scale `γ`, an offset `ε` and a
starting point `x0`, the iterates of diagonal AdaGrad are `x 0 = x0` and, in each coordinate `i`,
`x (t + 1) i = max (l i) (min (r i) (x t i - γ g t (x t) i / √S_{t,i}))`, where
`S_{t,i} = ε + ∑_{s ≤ t} g s (x s) i ²` is the offset plus the squares of the `i`-th subgradient
coordinates observed up to round `t`; the step is `0` when `S_{t,i} ≤ 0`, with `x / 0` and the
square root of a negative number read as `0`. When `l i ≤ r i`, `max (l i) (min (r i) y)` clamps
`y` to the interval `[l i, r i]`.

Source: introduced here, for AdaGrad for hyperrectangles of F. Orabona, *A Modern Introduction to
Online Learning*, lecture notes, arXiv:1912.13213v10 (the version read), Section 4.2.4,
Algorithm 4.1, which is stated there with the steps `√2 D_i / (2 √(∑_{j ≤ t} g_{j,i}²))` for the
side lengths `D_i = b_i - a_i` of the box, and which does not update a coordinate whose subgradient
coordinate is zero. -/
noncomputable def diagonalAdaGradIter (l r : I → ℝ) (g : ℕ → (I → ℝ) → I → ℝ) (γ ε : ℝ)
    (x0 : I → ℝ) (t : ℕ) : I → ℝ :=
  (diagonalAdaGradState l r g γ ε x0 t).1

variable {l r : I → ℝ} {g : ℕ → (I → ℝ) → I → ℝ} {γ ε : ℝ} {x0 : I → ℝ}

-- The second component of the state is, in each coordinate, the sum of the squared subgradient
-- coordinates so far.
theorem diagonalAdaGradState_snd (t : ℕ) (i : I) :
    (diagonalAdaGradState l r g γ ε x0 t).2 i =
      ∑ s ∈ range t, g s (diagonalAdaGradIter l r g γ ε x0 s) i ^ 2 := by
  induction t with
  | zero => simp [diagonalAdaGradState]
  | succ t ih =>
    rw [sum_range_succ, ← ih]
    rfl

-- Diagonal AdaGrad starts at `x0`.
theorem diagonalAdaGradIter_zero : diagonalAdaGradIter l r g γ ε x0 0 = x0 := rfl

-- The update of diagonal AdaGrad in each coordinate, with the sum `S_{t,i}` written out.
theorem diagonalAdaGradIter_succ (t : ℕ) (i : I) :
    diagonalAdaGradIter l r g γ ε x0 (t + 1) i =
      max (l i) (min (r i) (diagonalAdaGradIter l r g γ ε x0 t i -
        γ * g t (diagonalAdaGradIter l r g γ ε x0 t) i /
          √(ε + ∑ s ∈ range (t + 1), g s (diagonalAdaGradIter l r g γ ε x0 s) i ^ 2))) := by
  rw [sum_range_succ, ← diagonalAdaGradState_snd]
  rfl

-- Clamping to an interval moves a point no farther from any point of the interval.
private theorem abs_clamp_sub_le {a b u : ℝ} (hau : a ≤ u) (hub : u ≤ b) (y : ℝ) :
    |max a (min b y) - u| ≤ |y - u| := by
  have hab : a ≤ b := hau.trans hub
  rcases le_total y a with h | h
  · have hc : max a (min b y) = a := by
      rw [min_eq_right (h.trans hab)]
      exact max_eq_left h
    rw [hc, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total y b with h' | h'
    · rw [min_eq_right h', max_eq_right h]
    · have hc : max a (min b y) = b := by
        rw [min_eq_left h']
        exact max_eq_right hab
      rw [hc, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

/-- **Diagonal AdaGrad regret on a box.** Let `B = ∏_{i ∈ I} [l i, r i]` be a box in `ℝ^I`, for a
finite index type `I`, with `r i - l i ≤ D` for every `i` and `D > 0`, and let the losses `f t`
have subgradient maps `g t` on `B`: `f t x + ∑_i g t x i * (y i - x i) ≤ f t y` for `x, y ∈ B`.
Run diagonal AdaGrad (`diagonalAdaGradIter`) from `x0 ∈ B` with offset `ε ≥ 0` and step scale
`γ = D / √2`, producing the points `x t`. Then for every `u ∈ B` and every `T`:

1. the regret `∑_{t < T} (f t (x t) - f t u)` is at most
   `√2 D ∑_i √(ε + ∑_{t < T} g t (x t) i ²) - (D / √2) |I| √ε`;
2. if `ε = 0`, the regret is at most the dense bound `√2 D √(|I| ∑_i ∑_{t < T} g t (x t) i ²)`.

Source's version: Orabona's Theorem 4.32 states, for the box `{x ∈ ℝ^d : a_i ≤ x_i ≤ b_i}`, convex
losses subdifferentiable on it, rounds `t = 1, …, T` and Algorithm 4.1 with the side lengths
`D_i = b_i - a_i` in the steps, the bound `√2 ∑_i D_i √(∑_t g_{t,i}²)`; his equation (4.5) gives
`∑_i √(∑_t g_{t,i}²) ≤ √d √(∑_t ‖g_t‖²)` by the Cauchy–Schwarz inequality. Here every coordinate
uses the common bound `D` on the side lengths, the losses enter only through the subgradient
inequality on `B`, and the offset `ε`, the term `- (D / √2) |I| √ε` and part 2, which follows
from that inequality, are derived here.

Source: F. Orabona, *A Modern Introduction to Online Learning*, lecture notes,
arXiv:1912.13213v10 (the version read), Section 4.2.4, Algorithm 4.1, Theorem 4.32 and
equation (4.5). -/
theorem diagonalAdaGrad_regret_le [Fintype I] {f : ℕ → (I → ℝ) → ℝ}
    (hsub : ∀ t, ∀ x ∈ Set.Icc l r, ∀ y ∈ Set.Icc l r,
      f t x + ∑ i, g t x i * (y i - x i) ≤ f t y)
    {D : ℝ} (hD : 0 < D) (hlr : ∀ i, r i - l i ≤ D) (hε : 0 ≤ ε) (hx0 : x0 ∈ Set.Icc l r)
    {u : I → ℝ} (hu : u ∈ Set.Icc l r) (T : ℕ) :
    ∑ t ∈ range T, (f t (diagonalAdaGradIter l r g (D / √2) ε x0 t) - f t u) ≤
        √2 * D * ∑ i, √(ε + ∑ t ∈ range T, g t (diagonalAdaGradIter l r g (D / √2) ε x0 t) i ^ 2) -
          D / √2 * Fintype.card I * √ε ∧
      ∑ t ∈ range T, (f t (diagonalAdaGradIter l r g (D / √2) 0 x0 t) - f t u) ≤
        √2 * D * √(Fintype.card I *
          ∑ i, ∑ t ∈ range T, g t (diagonalAdaGradIter l r g (D / √2) 0 x0 t) i ^ 2) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hγ : 0 < D / √2 := div_pos hD h2
  have hcoef : D ^ 2 / (2 * (D / √2)) + D / √2 = √2 * D := by
    field_simp
    nlinarith [h22]
  have hlu (i : I) : l i ≤ u i := hu.1 i
  have hur (i : I) : u i ≤ r i := hu.2 i
  -- the bound for any offset `ε' ≥ 0`
  have main (ε' : ℝ) (hε' : 0 ≤ ε') :
      ∑ t ∈ range T, (f t (diagonalAdaGradIter l r g (D / √2) ε' x0 t) - f t u) ≤
        √2 * D * ∑ i, √(ε' + ∑ t ∈ range T,
          g t (diagonalAdaGradIter l r g (D / √2) ε' x0 t) i ^ 2) -
            D / √2 * Fintype.card I * √ε' := by
    set x := diagonalAdaGradIter l r g (D / √2) ε' x0 with hx
    have hB (t : ℕ) : x t ∈ Set.Icc l r := by
      cases t with
      | zero => exact hx0
      | succ t =>
        refine ⟨fun i => ?_, fun i => ?_⟩
        · rw [hx, diagonalAdaGradIter_succ]
          exact le_max_left _ _
        · rw [hx, diagonalAdaGradIter_succ]
          exact max_le ((hlu i).trans (hur i)) (min_le_left _ _)
    have hlin (t : ℕ) : f t (x t) - f t u ≤ ∑ i, g t (x t) i * (x t i - u i) := by
      have h := hsub t (x t) (hB t) u hu
      have hneg : ∑ i, g t (x t) i * (u i - x t i) = -∑ i, g t (x t) i * (x t i - u i) := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun i _ => by ring
      linarith
    -- the scalar bound in each coordinate
    have hcoord (i : I) : ∑ t ∈ range T, g t (x t) i * (x t i - u i) ≤
        √2 * D * √(ε' + ∑ t ∈ range T, g t (x t) i ^ 2) - D / √2 * √ε' := by
      have hsteps := sum_inner_le_of_adaptive_steps (D := D) (fun t => x t i)
        (fun t => g t (x t) i) (u i) hγ hε' (fun t => by
          have hl := (hB t).1 i
          have hr := (hB t).2 i
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [hlu i, hur i, hlr i])
        (fun t => by
          have hxs := diagonalAdaGradIter_succ (l := l) (r := r) (g := g) (γ := D / √2)
            (ε := ε') (x0 := x0) t i
          rw [← hx] at hxs
          simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul]
          rw [hxs]
          have hmul : D / √2 / √(ε' + ∑ s ∈ range (t + 1), g s (x s) i ^ 2) * g t (x t) i =
              D / √2 * g t (x t) i / √(ε' + ∑ s ∈ range (t + 1), g s (x s) i ^ 2) := by ring
          rw [hmul]
          exact abs_clamp_sub_le (hlu i) (hur i) _) T
      simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial] at hsteps
      rw [hcoef] at hsteps
      calc ∑ t ∈ range T, g t (x t) i * (x t i - u i)
          = ∑ t ∈ range T, (x t i - u i) * g t (x t) i :=
            sum_congr rfl fun t _ => mul_comm _ _
        _ ≤ _ := hsteps
    calc ∑ t ∈ range T, (f t (x t) - f t u)
        ≤ ∑ t ∈ range T, ∑ i, g t (x t) i * (x t i - u i) := sum_le_sum fun t _ => hlin t
      _ = ∑ i, ∑ t ∈ range T, g t (x t) i * (x t i - u i) := sum_comm
      _ ≤ ∑ i, (√2 * D * √(ε' + ∑ t ∈ range T, g t (x t) i ^ 2) - D / √2 * √ε') :=
          sum_le_sum fun i _ => hcoord i
      _ = √2 * D * ∑ i, √(ε' + ∑ t ∈ range T, g t (x t) i ^ 2) -
            D / √2 * Fintype.card I * √ε' := by
          rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
          ring
  refine ⟨main ε hε, ?_⟩
  set x := diagonalAdaGradIter l r g (D / √2) 0 x0 with hx
  have h := main 0 le_rfl
  simp only [Real.sqrt_zero, mul_zero, sub_zero, zero_add] at h
  -- the Cauchy–Schwarz inequality `∑_i √a_i ≤ √(|I| ∑_i a_i)`
  have hcs : ∑ i, √(∑ t ∈ range T, g t (x t) i ^ 2) ≤
      √(Fintype.card I * ∑ i, ∑ t ∈ range T, g t (x t) i ^ 2) := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := (univ : Finset I))
      (f := fun i => √(∑ t ∈ range T, g t (x t) i ^ 2))
    have hval (i : I) : √(∑ t ∈ range T, g t (x t) i ^ 2) ^ 2 =
        ∑ t ∈ range T, g t (x t) i ^ 2 :=
      Real.sq_sqrt (sum_nonneg fun t _ => sq_nonneg _)
    simp only [hval, card_univ] at hsq
    exact Real.le_sqrt_of_sq_le hsq
  calc ∑ t ∈ range T, (f t (x t) - f t u)
      ≤ √2 * D * ∑ i, √(∑ t ∈ range T, g t (x t) i ^ 2) := h
    _ ≤ √2 * D * √(Fintype.card I * ∑ i, ∑ t ∈ range T, g t (x t) i ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)

end Diagonal

end Cslib.MachineLearning.AdaGrad
