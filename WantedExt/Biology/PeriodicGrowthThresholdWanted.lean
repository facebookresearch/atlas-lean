/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Wanted: threshold periodic solution of a monotone periodic growth equation

For `x' = x F(t, x)` with `F` continuous, locally Lipschitz in `x`, `1`-periodic in `t`, strictly
increasing in `x` and bounded (`IsGrowthRate`), the mean `F_A = ∫₀¹ F(s, 0) ds` decides the
dynamics: if `F_A > 0` every positive solution tends to `+∞`, and if `F_A < 0` and
`F(t, x) → f(t) > 0` uniformly as `x → ∞`, a positive `1`-periodic threshold `γ` separates
extinction from escape and is the unique positive periodic solution. The statement
`threshold_periodic_solution` also gives the convergence of `x' = F(t) - G(t) x` to an explicit
periodic function, and the threshold for the tumour equation `x' = x (g - H(t) / (1 + x))`.

## References

* U. Foryś, M. Bodnar and Y. Kogan, *Asymptotic dynamics of some t-periodic one-dimensional
  model with application to prostate cancer immunotherapy*, Journal of Mathematical Biology 73
  (2016), 867–883, Eq. (1) with (A1)–(A4), Theorems 1–2, Eq. (7)–(9), Lemma 1 and Theorem 3,
  https://doi.org/10.1007/s00285-016-0978-4.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace WantedExt.Biology.PeriodicGrowthThresholdWanted

/-- **Standing assumptions on the growth rate.** For `F : ℝ → ℝ → ℝ` on `[0, ∞)²`: (A1) `F` is
continuous on `[0, ∞)²` and locally Lipschitz in `x`, uniformly in `t`, on bounded sets of `x`;
(A2) `F (t + 1) x = F t x`; (A3) `F t` is strictly increasing on `[0, ∞)`; and (A4) `F` is
bounded on `[0, ∞)²`.

Source: U. Foryś, M. Bodnar and Y. Kogan, Journal of Mathematical Biology 73 (2016), 867–883,
Eq. (1) and assumptions (A1)–(A4). -/
def IsGrowthRate (F : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) ∧
  (∀ X ≥ (0 : ℝ), ∃ L : ℝ, ∀ t ≥ (0 : ℝ), ∀ x ∈ Set.Icc (0 : ℝ) X, ∀ y ∈ Set.Icc (0 : ℝ) X,
    |F t x - F t y| ≤ L * |x - y|) ∧
  (∀ t ≥ (0 : ℝ), ∀ x ≥ (0 : ℝ), F (t + 1) x = F t x) ∧
  (∀ t ≥ (0 : ℝ), StrictMonoOn (F t) (Set.Ici 0)) ∧
  (∃ M : ℝ, ∀ t ≥ (0 : ℝ), ∀ x ≥ (0 : ℝ), |F t x| ≤ M)

/-- **Nonnegative solution from `(t₀, x₀)`.** `x t₀ = x₀`, `x` is nonnegative on `[t₀, ∞)`, and
`x' = x F(t, x)` there (with the derivative taken within `[t₀, ∞)`).

Source: U. Foryś, M. Bodnar and Y. Kogan, Journal of Mathematical Biology 73 (2016), 867–883,
Eq. (1). -/
def IsSolution (F : ℝ → ℝ → ℝ) (t₀ x₀ : ℝ) (x : ℝ → ℝ) : Prop :=
  x t₀ = x₀ ∧ (∀ t ≥ t₀, 0 ≤ x t) ∧
    ∀ t ≥ t₀, HasDerivWithinAt x (x t * F t (x t)) (Set.Ici t₀) t

/-- **The mean growth rate at `0`.** `F_A = ∫₀¹ F(s, 0) ds`.

Source: U. Foryś, M. Bodnar and Y. Kogan, Journal of Mathematical Biology 73 (2016), 867–883,
Theorems 1 and 2. -/
noncomputable def meanRateAtZero (F : ℝ → ℝ → ℝ) : ℝ := ∫ s in (0 : ℝ)..1, F s 0

/-- **The periodic limit of linear periodic forcing.** For `1`-periodic `F` and `G`, with
`G_A = ∫₀¹ G` and `K = ∫₀¹ F(s) e^{-∫_s^1 G} ds`,
`x*(t) = K / (1 - e^{-G_A}) e^{-∫_0^{{t}} G} + ∫_0^{{t}} F(s) e^{-∫_s^{{t}} G} ds`, where
`{t} = t - ⌊t⌋`.

Source: U. Foryś, M. Bodnar and Y. Kogan, Journal of Mathematical Biology 73 (2016), 867–883,
Lemma 1 and its proof. -/
noncomputable def periodicLimit (F G : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..1, F s * Real.exp (-∫ u in s..1, G u)) /
      (1 - Real.exp (-∫ u in (0 : ℝ)..1, G u)) * Real.exp (-∫ u in (0 : ℝ)..Int.fract t, G u) +
    ∫ s in (0 : ℝ)..Int.fract t, F s * Real.exp (-∫ u in s..Int.fract t, G u)

/-- **A threshold periodic solution.** `γ` is positive and `1`-periodic on `[0, ∞)`, and for all
`t₀ ≥ 0`, every nonnegative solution of `x' = x F(t, x)` from `(t₀, x₀)` converges to `0` if
`x₀ < γ(t₀)`, tends to `+∞` if `x₀ > γ(t₀)`, and equals `γ` on `[t₀, ∞)` if `x₀ = γ(t₀)`; and
`γ` is the only positive `1`-periodic solution: every solution from `(t₀, x₀)` with `x₀ > 0` that
is `1`-periodic on `[t₀, ∞)` starts at `γ(t₀)`.

Source: U. Foryś, M. Bodnar and Y. Kogan, Journal of Mathematical Biology 73 (2016), 867–883,
Theorem 2. The source does not prove that `γ` is the only positive periodic solution; it follows
from the dichotomy. -/
def IsThresholdPeriodic (F : ℝ → ℝ → ℝ) (γ : ℝ → ℝ) : Prop :=
  (∀ t ≥ (0 : ℝ), 0 < γ t ∧ γ (t + 1) = γ t) ∧
  ∀ t₀ ≥ (0 : ℝ), ∀ x₀ ≥ (0 : ℝ), ∀ x : ℝ → ℝ, IsSolution F t₀ x₀ x →
    (x₀ < γ t₀ → Tendsto x atTop (𝓝 0)) ∧
    (γ t₀ < x₀ → Tendsto x atTop atTop) ∧
    (x₀ = γ t₀ → ∀ t ≥ t₀, x t = γ t) ∧
    (0 < x₀ → (∀ t ≥ t₀, x (t + 1) = x t) → x₀ = γ t₀)

/-- **Threshold periodic solution of a monotone periodic growth equation.** Let `F` satisfy
(A1)–(A4) (`IsGrowthRate`) and write `F_A = ∫₀¹ F(s, 0) ds`. Then:

* (well-posedness) for every `t₀ ≥ 0` and `x₀ ≥ 0` there is a nonnegative solution of
  `x' = x F(t, x)` from `(t₀, x₀)` on `[t₀, ∞)`, any two agree on `[t₀, ∞)`, and it is positive
  on `[t₀, ∞)` when `x₀ > 0`;
* (Theorem 1) if `F_A > 0`, every solution with `x₀ > 0` tends to `+∞`;
* (Theorem 2) if `F_A < 0` and `F(t, x) → f(t)` uniformly in `t ≥ 0` as `x → ∞` for some `f`
  with `f(t) > 0` for `t ≥ 0`, there is a positive `1`-periodic `γ` such that solutions with
  `x₀ < γ(t₀)` converge to `0`, those with `x₀ > γ(t₀)` tend to `+∞`, the solution with
  `x₀ = γ(t₀)` is `γ`, and `γ` is the unique positive periodic solution
  (`IsThresholdPeriodic`; the source does not prove that `γ` is the only positive periodic
  solution; it follows from the dichotomy);
* (linear periodic forcing) for `1`-periodic `F` and `G` with `G > 0`, continuous (continuity is
  this statement's, so that the solution is classical), the solution
  of `x' = F(t) - G(t) x` with `x(0) = 0` satisfies `|x(t) - x*(t)| → 0` for the `1`-periodic
  `x* = periodicLimit F G`;
* (tumour equation) for `g > 0` and a continuous `1`-periodic `H > 0` with
  `H_A = ∫₀¹ H`, the equation `x' = x (g - H(t) / (1 + x))` has every positive solution tending
  to `+∞` if `g > H_A`, and has a threshold periodic solution if `g < H_A`.

The source applies the last item to the tumour size of a seven-equation model of prostate cancer
vaccination, whose immune variables become asymptotically periodic by the lemma; that model is
not stated here.

Source: U. Foryś, M. Bodnar and Y. Kogan, *Asymptotic dynamics of some t-periodic
one-dimensional model with application to prostate cancer immunotherapy*, Journal of
Mathematical Biology 73 (2016), 867–883, Remark 1 (well-posedness, stated there without proof),
Theorems 1–3 and Lemma 1. -/
theorem_wanted threshold_periodic_solution :
    (∀ F : ℝ → ℝ → ℝ, IsGrowthRate F → ∀ t₀ ≥ (0 : ℝ), ∀ x₀ ≥ (0 : ℝ),
      (∃ x : ℝ → ℝ, IsSolution F t₀ x₀ x) ∧
      (∀ x y : ℝ → ℝ, IsSolution F t₀ x₀ x → IsSolution F t₀ x₀ y → ∀ t ≥ t₀, x t = y t) ∧
      (0 < x₀ → ∀ x : ℝ → ℝ, IsSolution F t₀ x₀ x → ∀ t ≥ t₀, 0 < x t)) ∧
    (∀ F : ℝ → ℝ → ℝ, IsGrowthRate F → 0 < meanRateAtZero F →
      ∀ t₀ ≥ (0 : ℝ), ∀ x₀ > (0 : ℝ), ∀ x : ℝ → ℝ, IsSolution F t₀ x₀ x →
        Tendsto x atTop atTop) ∧
    (∀ F : ℝ → ℝ → ℝ, IsGrowthRate F → meanRateAtZero F < 0 → ∀ f : ℝ → ℝ,
      (∀ t ≥ (0 : ℝ), 0 < f t) →
      (∀ ε > (0 : ℝ), ∃ X : ℝ, ∀ x ≥ X, ∀ t ≥ (0 : ℝ), |F t x - f t| < ε) →
      ∃ γ : ℝ → ℝ, IsThresholdPeriodic F γ) ∧
    (∀ F G : ℝ → ℝ, Continuous F → Continuous G → (∀ t, F (t + 1) = F t) →
      (∀ t, G (t + 1) = G t) → (∀ t, 0 < G t) → ∀ x : ℝ → ℝ, x 0 = 0 →
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt x (F t - G t * x t) (Set.Ici 0) t) →
      Tendsto (fun t => |x t - periodicLimit F G t|) atTop (𝓝 0)) ∧
    (∀ (g : ℝ) (H : ℝ → ℝ), 0 < g → Continuous H → (∀ t, H (t + 1) = H t) →
      (∀ t, 0 < H t) →
      (∫ s in (0 : ℝ)..1, H s < g → ∀ t₀ ≥ (0 : ℝ), ∀ x₀ > (0 : ℝ), ∀ x : ℝ → ℝ,
        IsSolution (fun t y => g - H t / (1 + y)) t₀ x₀ x → Tendsto x atTop atTop) ∧
      (g < ∫ s in (0 : ℝ)..1, H s →
        ∃ γ : ℝ → ℝ, IsThresholdPeriodic (fun t y => g - H t / (1 + y)) γ))

end WantedExt.Biology.PeriodicGrowthThresholdWanted
