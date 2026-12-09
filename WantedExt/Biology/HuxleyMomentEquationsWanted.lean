/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

namespace WantedExt.Biology.HuxleyMomentEquationsWanted

open MeasureTheory Filter Topology

/-- **Raw moments of the Huxley attachment field.** The raw moment
`M_k(t) = ∫ x, x^k n(x,t)` of the attachment field. -/
noncomputable def rawMoment (n : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, x ^ k * n x t

/-- **Binding moments of the Huxley attachment rate.** The binding moment
`b_k = ∫ x, x^k f(x)`. -/
noncomputable def bindingMoment (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x : ℝ, x ^ k * f x

/-- **Exact moment equation of the Huxley crossbridge model.** Let `n` be the attachment
field, `v` the shortening velocity, `f` and `g` the binding and unbinding rates, `k` the
moment order and `t` the time. Assume `f` and `g` are nonnegative; `n x` is differentiable
at `t` for every `x`; `n · t` is differentiable at every `x`; the kinetic equation
`∂ₜn(x,t) - v(t) ∂ₓn(x,t) = f(x) - (f(x) + g(x)) n(x,t)` holds for every `x`; the functions
`x^k n(x,t)`, `x^k f(x)`, `x^k ∂ₜn(x,t)`, `x^k ∂ₓn(x,t)` and `x^k (f(x) + g(x)) n(x,t)` are
integrable over `ℝ`, as is `x^(k-1) n(x,t)` when `k ≠ 0`; the raw moment `M_k` has
derivative `∫ x, x^k ∂ₜn(x,t)` at `t`; and `x^k n(x,t)` tends to `0` as `x → -∞` and as
`x → +∞`. Then `M_k'(t) + v(t) k M_{k-1}(t) = b_k - ∫ x, x^k (f(x) + g(x)) n(x,t)`, where
for `k = 0` the transport term is read as `0`.

Source: G. M. Donovan, "Generalized distribution-moment approximation for kinetic theories
of muscular contraction", Mathematical Biosciences 329 (2020), 108455,
https://doi.org/10.1016/j.mbs.2020.108455, p. 2, §2.1 equation (1) and §2.2 equations (2)–(4). -/
theorem_wanted moment_equation (n : ℝ → ℝ → ℝ) (v f g : ℝ → ℝ) (k : ℕ) (t : ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hn_time : ∀ x, DifferentiableAt ℝ (n x) t)
    (hn_space : ∀ x, DifferentiableAt ℝ (fun y => n y t) x)
    (hkinetics : ∀ x, deriv (n x) t - v t * deriv (fun y => n y t) x =
      f x - (f x + g x) * n x t)
    (hmoment : Integrable (fun x : ℝ => x ^ k * n x t))
    (hprevious : k ≠ 0 → Integrable (fun x : ℝ => x ^ (k - 1) * n x t))
    (hbinding : Integrable (fun x : ℝ => x ^ k * f x))
    (htime : Integrable (fun x : ℝ => x ^ k * deriv (n x) t))
    (hspace : Integrable (fun x : ℝ => x ^ k * deriv (fun y => n y t) x))
    (hloss : Integrable (fun x : ℝ => x ^ k * (f x + g x) * n x t))
    (hinterchange : HasDerivAt (rawMoment n k)
      (∫ x : ℝ, x ^ k * deriv (n x) t) t)
    (h_bot : Tendsto (fun x : ℝ => x ^ k * n x t) atBot (𝓝 0))
    (h_top : Tendsto (fun x : ℝ => x ^ k * n x t) atTop (𝓝 0)) :
    deriv (rawMoment n k) t + v t * (k : ℝ) * rawMoment n (k - 1) t =
      bindingMoment f k - ∫ x : ℝ, x ^ k * (f x + g x) * n x t

end WantedExt.Biology.HuxleyMomentEquationsWanted
