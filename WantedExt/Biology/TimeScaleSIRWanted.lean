/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The dynamic SIR model on time scales

A time scale is a nonempty closed set `T ⊆ ℝ`. On it, the forward jump `σ`, the graininess
`μ = σ - id`, the delta (Hilger) derivative, rd-continuity, the delta integral and the time-scale
exponential `e_p` unify derivatives and differences. Lemos-Silva, Vaz and Torres's dynamic SIR
model

  `x^Δ = -b x^σ y / (x + y)`,   `y^Δ = b x^σ y / (x + y) - c y^σ`,   `z^Δ = c y^σ`

has the explicit solution `x = e_{⊖g}(·, t₀) x₀`, `y = e_{⊖(f ⊕ g)}(·, t₀) y₀`,
`z = N - e_{⊖g}(·, t₀) (x₀ + e_{⊖f}(·, t₀) y₀)`. The wanted statement
`explicit_solution_dynamic_sir` records it with its conservation, positivity and long-time
behaviour.

## Remarks

Nothing in this file proves these facts about the definitions below. Cabada and Vivero show
that, for rd-continuous `f`, `deltaIntegral` agrees with the Cauchy delta integral of Bohner and
Peterson. Bohner and Peterson show that, for an rd-continuous regressive `p` and `s ∈ T`,
`e_p(·, s)` is the unique solution of `y^Δ = p y`, `y(s) = 1`; for a positively regressive `p`
their complex logarithm in the cylinder transformation is the real one used in `deltaExp`.

## References

* M. Bohner and A. Peterson, *Dynamic Equations on Time Scales*, Birkhäuser (2001), Sections 1.1
  (jump operators, dense and scattered points), 1.4 (Cauchy integral) and 2.2 (cylinder
  transformation, `⊕`, `⊖` and the exponential function).
* A. Cabada and D. R. Vivero, "Expression of the Lebesgue Δ-integral on time scales as a usual
  Lebesgue integral; application to the calculus of Δ-antiderivatives", *Math. Comput.
  Modelling* 43(1–2) (2006), 194–207.
* M. Lemos-Silva, S. Vaz and D. F. M. Torres, "A consistent SIR model on time scales with exact
  solution", *Nonlinear Dynamics* 113(25) (2025), 34439–34450, Sections 2 and 3,
  https://doi.org/10.1007/s11071-025-11758-0 (preprint arXiv:2509.22675; numbering as in its
  version 1).
-/

@[expose] public section

namespace WantedExt.Biology.TimeScaleSIRWanted

open Set Filter
open scoped Topology

open scoped Classical in
/-- The forward jump `σ(t) = inf {s ∈ T | s > t}`, with the convention `σ(t) = t` when no point
of `T` exceeds `t` (so `σ(max T) = max T`).

Source: Lemos-Silva, Vaz and Torres, Definition 1; the convention for an empty set is Bohner and
Peterson's `inf ∅ = sup T` (Section 1.1). -/
noncomputable def forwardJump (T : Set ℝ) (t : ℝ) : ℝ :=
  if (T ∩ Ioi t).Nonempty then sInf (T ∩ Ioi t) else t

/-- The graininess `μ(t) = σ(t) - t`.

Source: Lemos-Silva, Vaz and Torres, Definition 2. -/
noncomputable def graininess (T : Set ℝ) (t : ℝ) : ℝ :=
  forwardJump T t - t

/-- `t` is right-dense in `T`: points of `T` greater than `t` accumulate at `t`.

Source: Bohner and Peterson, Section 1.1 (`t < sup T` and `σ(t) = t`, which for `t ∈ T` is this
closure condition), as used in Lemos-Silva, Vaz and Torres, Definition 3. -/
def IsRightDense (T : Set ℝ) (t : ℝ) : Prop :=
  t ∈ closure (T ∩ Ioi t)

/-- `t` is left-dense in `T`: points of `T` smaller than `t` accumulate at `t`.

Source: Bohner and Peterson, Section 1.1 (`t > inf T` and `ρ(t) = t`, which for `t ∈ T` is this
closure condition), as used in Lemos-Silva, Vaz and Torres, Definition 3. -/
def IsLeftDense (T : Set ℝ) (t : ℝ) : Prop :=
  t ∈ closure (T ∩ Iio t)

/-- `T^κ`: the points of `T` other than a left-scattered maximum of `T`, the points at which the
delta derivative is defined. A maximum `m` is left-scattered when some point of `T` is below it
and `m` is not left-dense.

Source: Lemos-Silva, Vaz and Torres, Section 2, the definition of `T^κ` before Definition 5. -/
def kappa (T : Set ℝ) : Set ℝ :=
  {t ∈ T | ¬ (IsGreatest T t ∧ (T ∩ Iio t).Nonempty ∧ ¬ IsLeftDense T t)}

/-- `f` has delta (Hilger) derivative `f'` at `t` on `T`: for every `ε > 0` there is `δ > 0` with
`|f(σ(t)) - f(s) - f' (σ(t) - s)| ≤ ε |σ(t) - s|` for all `s ∈ T` with `|s - t| < δ`.

Source: Lemos-Silva, Vaz and Torres, Definition 5. -/
def HasDeltaDerivAt (T : Set ℝ) (f : ℝ → ℝ) (f' t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ T, |s - t| < δ →
    |f (forwardJump T t) - f s - f' * (forwardJump T t - s)| ≤
      ε * |forwardJump T t - s|

/-- `f` is rd-continuous on `T`: continuous (as a function on `T`) at every right-dense point of
`T`, with a finite left-sided limit at every left-dense point of `T`.

Source: Lemos-Silva, Vaz and Torres, Definition 3. -/
def RdContinuous (T : Set ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ t ∈ T, IsRightDense T t → ContinuousWithinAt f T t) ∧
  (∀ t ∈ T, IsLeftDense T t → ∃ L : ℝ, Tendsto f (𝓝[T ∩ Iio t] t) (𝓝 L))

/-- The delta integral `∫_a^b f(τ) Δτ` over `T`, for `a, b ∈ T`: the oriented interval integral
over `[a, b]` of the extension of `f` that is constant, equal to `f(t)`, on each gap
`(t, σ(t))` of `T` (its value at `s` is `f` at the greatest point of `T` not exceeding `s`).
Lean's conventions apply: it is `0` when the extension is not integrable on `[a, b]`.

Source: Cabada and Vivero (2006), the expression of the Lebesgue delta integral as a Lebesgue
integral of this extension. -/
noncomputable def deltaIntegral (T : Set ℝ) (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ s in a..b, f (sSup (T ∩ Iic s))

/-- The cylinder transformation `ξ_h(z) = log(1 + h z) / h`, with `ξ_0(z) = z`. It uses the real
logarithm, so it is the cylinder transformation only where `1 + h z > 0`: elsewhere
`Real.log` takes the logarithm of the absolute value, and `Real.log 0 = 0`.

Source: Bohner and Peterson, Section 2.2. -/
noncomputable def cylinder (h z : ℝ) : ℝ :=
  if h = 0 then z else Real.log (1 + h * z) / h

/-- The time-scale exponential `e_p(t, s) = exp (∫_s^t ξ_{μ(τ)}(p(τ)) Δτ)`. Through `cylinder` it
is the exponential function only for a positively regressive `p` (`1 + μ p > 0` on `T`), the only
case used here.

Source: Bohner and Peterson, Section 2.2. -/
noncomputable def deltaExp (T : Set ℝ) (p : ℝ → ℝ) (t s : ℝ) : ℝ :=
  Real.exp (deltaIntegral T (fun τ => cylinder (graininess T τ) (p τ)) s t)

/-- The circle minus `⊖p = -p / (1 + μ p)`, with Lean's convention `-p / 0 = 0` where
`1 + μ p = 0`.

Source: Bohner and Peterson, Section 2.2. -/
noncomputable def ominus (T : Set ℝ) (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  -p t / (1 + graininess T t * p t)

/-- The circle plus `p ⊕ q = p + q + μ p q`.

Source: Bohner and Peterson, Section 2.2. -/
noncomputable def oplus (T : Set ℝ) (p q : ℝ → ℝ) (t : ℝ) : ℝ :=
  p t + q t + graininess T t * p t * q t

/-- The rate `f = (c - b) / (1 + b μ)` (with Lean's convention for division by zero, which does
not arise for `b ≥ 0`). Along a solution, the ratio `x / y` of susceptible to infected
individuals satisfies `(x / y)^Δ = f (x / y)`, so it grows at rate `f`, while `y / x` satisfies
`(y / x)^Δ = -f (y / x)^σ`.

Source: Lemos-Silva, Vaz and Torres, equation (8) and the proof of Theorem 6. -/
noncomputable def ratioRate (T : Set ℝ) (b c : ℝ → ℝ) (t : ℝ) : ℝ :=
  (c t - b t) / (1 + b t * graininess T t)

/-- The susceptible depletion rate `g = b κ / (e_f(·, t₀) + κ)`, with `f = ratioRate T b c` (with
Lean's convention for division by zero, which does not arise when `κ > 0`).

Source: Lemos-Silva, Vaz and Torres, equation (8). -/
noncomputable def depletionRate (T : Set ℝ) (b c : ℝ → ℝ) (t₀ κ t : ℝ) : ℝ :=
  b t * κ / (deltaExp T (ratioRate T b c) t t₀ + κ)

/-- `(x, y, z)` solves the dynamic SIR model on `T` with rates `b` and `c`: `x + y ≠ 0` on `T`,
and at every `t ∈ T^κ`, `x^Δ = -b x^σ y / (x + y)`, `y^Δ = b x^σ y / (x + y) - c y^σ` and
`z^Δ = c y^σ`, where `x^σ = x ∘ σ`. The condition `x + y ≠ 0` makes the right-hand sides
defined; the source also asks `x, y > 0` and `z ≥ 0`, which this predicate does not.

Source: Lemos-Silva, Vaz and Torres, model (4). -/
def IsDynamicSIRSolution (T : Set ℝ) (b c x y z : ℝ → ℝ) : Prop :=
  (∀ t ∈ T, x t + y t ≠ 0) ∧
  ∀ t ∈ kappa T,
    HasDeltaDerivAt T x (-(b t * x (forwardJump T t) * y t / (x t + y t))) t ∧
    HasDeltaDerivAt T y
      (b t * x (forwardJump T t) * y t / (x t + y t) - c t * y (forwardJump T t)) t ∧
    HasDeltaDerivAt T z (c t * y (forwardJump T t)) t

/-- The explicit susceptible component `x(t) = e_{⊖g}(t, t₀) x₀`, with `κ = y₀ / x₀` and
`g = depletionRate T b c t₀ κ`.

Source: Lemos-Silva, Vaz and Torres, equation (7). -/
noncomputable def explicitSusceptible (T : Set ℝ) (b c : ℝ → ℝ) (t₀ x₀ y₀ t : ℝ) : ℝ :=
  deltaExp T (ominus T (depletionRate T b c t₀ (y₀ / x₀))) t t₀ * x₀

/-- The explicit infected component `y(t) = e_{⊖(f ⊕ g)}(t, t₀) y₀`, with `κ = y₀ / x₀`,
`f = ratioRate T b c` and `g = depletionRate T b c t₀ κ`.

Source: Lemos-Silva, Vaz and Torres, equation (7). -/
noncomputable def explicitInfected (T : Set ℝ) (b c : ℝ → ℝ) (t₀ x₀ y₀ t : ℝ) : ℝ :=
  deltaExp T (ominus T (oplus T (ratioRate T b c) (depletionRate T b c t₀ (y₀ / x₀)))) t t₀ * y₀

/-- The explicit removed component `z(t) = N - e_{⊖g}(t, t₀) (x₀ + e_{⊖f}(t, t₀) y₀)`, with
`N = x₀ + y₀ + z₀`, `κ = y₀ / x₀`, `f = ratioRate T b c` and `g = depletionRate T b c t₀ κ`.

Source: Lemos-Silva, Vaz and Torres, equation (7). -/
noncomputable def explicitRemoved (T : Set ℝ) (b c : ℝ → ℝ) (t₀ x₀ y₀ z₀ t : ℝ) : ℝ :=
  x₀ + y₀ + z₀ - deltaExp T (ominus T (depletionRate T b c t₀ (y₀ / x₀))) t t₀ *
    (x₀ + deltaExp T (ominus T (ratioRate T b c)) t t₀ * y₀)

/-- **Explicit solution of the dynamic SIR model on time scales.** Let `T` be a time scale,
`t₀ ∈ T`, `b, c : T → [0, ∞)` rd-continuous, `x₀, y₀ > 0`, `z₀ ≥ 0`, `N = x₀ + y₀ + z₀`,
`κ = y₀ / x₀`, `f = (c - b) / (1 + b μ)` and `g = b κ / (e_f(·, t₀) + κ)`, and let `x`, `y`, `z`
be the functions `e_{⊖g}(·, t₀) x₀`, `e_{⊖(f ⊕ g)}(·, t₀) y₀` and
`N - e_{⊖g}(·, t₀) (x₀ + e_{⊖f}(·, t₀) y₀)`. If `f` and `g` are regressive, then:

* `(x, y, z)` solves the dynamic SIR model `x^Δ = -b x^σ y / (x + y)`,
  `y^Δ = b x^σ y / (x + y) - c y^σ`, `z^Δ = c y^σ` on `T` with `x(t₀) = x₀`, `y(t₀) = y₀`,
  `z(t₀) = z₀`, and it is the only solution of this initial value problem on `T`;
* `f` and `g` are positively regressive; `x + y + z = N`, `x > 0` and `y > 0` on all of `T`;
  and `z(t) ≥ z₀` for `t ≥ t₀`;
* on `T = ℝ` with `z₀ = 0` and `c > 0`, `z(t) < 0` for every `t < t₀`.

If `T` is unbounded above (limits as `t → ∞` in `T`):

* if `∫_{t₀}^t f Δτ ≤ l` for some `l > 0` and all `t ≥ t₀` in `T`, and `∫_{t₀}^∞ b Δτ = ∞`,
  then `x(t) → 0`; if moreover `∫_{t₀}^t (b - c) / (1 + c μ) Δτ ≤ l'` (this integrand is `⊖f`)
  for some `l'` and all `t ≥ t₀` in `T`, then `(x, y, z) → (0, 0, N)`;
* in particular `(x, y, z) → (0, 0, N)` when `b = c` on `T` and `∫_{t₀}^∞ b Δτ = ∞`;
* if `b ≤ m f` on `T` for some `m > 0` and `∫_{t₀}^∞ f Δτ = ∞`, then
  `(x, y, z) → (α, 0, N - α)` for some `0 ≤ α ≤ N`, and `α > 0` if moreover
  `∫_{t₀}^∞ g Δτ < ∞`.

The model's right-hand sides need `x + y ≠ 0`, which the solution predicate requires on `T`.
Regressivity of `f` and `g` is the source's hypothesis; the positive regressivity of both is a
conclusion, so it is not needed (hence the leading underscores). The exponentials are those of
positively regressive functions, the only ones `deltaExp` covers. `∫_{t₀}^∞ b Δτ = ∞` and
`∫_{t₀}^∞ f Δτ = ∞` mean that the integrals up to `t` tend to infinity, and
`∫_{t₀}^∞ g Δτ < ∞` that they converge.

The source states nonnegativity of `z` on all of `T` (Proposition 1), convergence to
`(0, 0, N)` under the first two long-time hypotheses alone (Theorem 7), and `0 < α` under the
two hypotheses of Theorem 8 alone; the statement keeps nonnegativity of `z` forward in time,
adds the bound on `∫ ⊖f`, and adds the convergence of `∫ g` for `α > 0`, which make these hold.
The source does not prove the example on `T = ℝ`, the added cases, the bound `z ≥ z₀` (it states
`z ≥ 0`), or uniqueness among all real solutions with `x + y ≠ 0`: its model takes `x, y > 0`
and `z ≥ 0`, and its Theorem 6 concerns those solutions.

Source: M. Lemos-Silva, S. Vaz and D. F. M. Torres, "A consistent SIR model on time scales with
exact solution", *Nonlinear Dynamics* 113(25) (2025), 34439–34450, Section 3: model (4),
Remark 1 (conservation), Theorem 6 with equations (7) and (8), Lemma 3 (positive regressivity),
Proposition 1, Theorems 7 and 8 and Corollary 1 (numbering of preprint arXiv:2509.22675v1),
https://doi.org/10.1007/s11071-025-11758-0 (preprint arXiv:2509.22675). -/
theorem_wanted explicit_solution_dynamic_sir
    (T : Set ℝ) (hT : IsClosed T) (t₀ : ℝ) (ht₀ : t₀ ∈ T) (b c : ℝ → ℝ)
    (hb : RdContinuous T b) (hc : RdContinuous T c)
    (hb_nonneg : ∀ t ∈ T, 0 ≤ b t) (hc_nonneg : ∀ t ∈ T, 0 ≤ c t)
    (x₀ y₀ z₀ : ℝ) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hz₀ : 0 ≤ z₀)
    (_hf_reg : ∀ t ∈ T, 1 + graininess T t * ratioRate T b c t ≠ 0)
    (_hg_reg : ∀ t ∈ T, 1 + graininess T t * depletionRate T b c t₀ (y₀ / x₀) t ≠ 0) :
    let N := x₀ + y₀ + z₀
    let f := ratioRate T b c
    let g := depletionRate T b c t₀ (y₀ / x₀)
    let x := explicitSusceptible T b c t₀ x₀ y₀
    let y := explicitInfected T b c t₀ x₀ y₀
    let z := explicitRemoved T b c t₀ x₀ y₀ z₀
    -- the explicit solution solves the initial value problem
    (IsDynamicSIRSolution T b c x y z ∧ x t₀ = x₀ ∧ y t₀ = y₀ ∧ z t₀ = z₀) ∧
    -- and is its only solution on `T`
    (∀ x' y' z' : ℝ → ℝ, IsDynamicSIRSolution T b c x' y' z' →
      x' t₀ = x₀ → y' t₀ = y₀ → z' t₀ = z₀ →
      ∀ t ∈ T, x' t = x t ∧ y' t = y t ∧ z' t = z t) ∧
    -- positive regressivity, conservation, positivity and forward growth of `z`
    (∀ t ∈ T, 0 < 1 + graininess T t * f t ∧ 0 < 1 + graininess T t * g t) ∧
    (∀ t ∈ T, x t + y t + z t = N ∧ 0 < x t ∧ 0 < y t) ∧
    (∀ t ∈ T, t₀ ≤ t → z₀ ≤ z t) ∧
    -- backward in time `z` can be negative
    (T = univ → z₀ = 0 → (∀ t, 0 < c t) → ∀ t < t₀, z t < 0) ∧
    -- long-time behaviour
    (¬ BddAbove T →
      ((∃ l : ℝ, 0 < l ∧ ∀ t ∈ T, t₀ ≤ t → deltaIntegral T f t₀ t ≤ l) →
        Tendsto (fun t => deltaIntegral T b t₀ t) (atTop ⊓ 𝓟 T) atTop →
        Tendsto x (atTop ⊓ 𝓟 T) (𝓝 0) ∧
        ((∃ l' : ℝ, ∀ t ∈ T, t₀ ≤ t →
            deltaIntegral T (fun τ => (b τ - c τ) / (1 + c τ * graininess T τ)) t₀ t ≤ l') →
          Tendsto x (atTop ⊓ 𝓟 T) (𝓝 0) ∧ Tendsto y (atTop ⊓ 𝓟 T) (𝓝 0) ∧
            Tendsto z (atTop ⊓ 𝓟 T) (𝓝 N))) ∧
      ((∀ t ∈ T, b t = c t) →
        Tendsto (fun t => deltaIntegral T b t₀ t) (atTop ⊓ 𝓟 T) atTop →
        Tendsto x (atTop ⊓ 𝓟 T) (𝓝 0) ∧ Tendsto y (atTop ⊓ 𝓟 T) (𝓝 0) ∧
          Tendsto z (atTop ⊓ 𝓟 T) (𝓝 N)) ∧
      ((∃ m : ℝ, 0 < m ∧ ∀ t ∈ T, b t ≤ m * f t) →
        Tendsto (fun t => deltaIntegral T f t₀ t) (atTop ⊓ 𝓟 T) atTop →
        ∃ α : ℝ, 0 ≤ α ∧ α ≤ N ∧ Tendsto x (atTop ⊓ 𝓟 T) (𝓝 α) ∧
          Tendsto y (atTop ⊓ 𝓟 T) (𝓝 0) ∧ Tendsto z (atTop ⊓ 𝓟 T) (𝓝 (N - α)) ∧
          ((∃ L : ℝ, Tendsto (fun t => deltaIntegral T g t₀ t) (atTop ⊓ 𝓟 T) (𝓝 L)) →
            0 < α)))

end WantedExt.Biology.TimeScaleSIRWanted
