/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Physiology.HuxleyMoments
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper


/-!
# Moment equations of the Huxley crossbridge model

`WantedExt.Biology.HuxleyMomentEquationsWanted.moment_equation` integrates the weighted
kinetic equation using the assumed derivative of the raw moment. The private helper
`WantedExt.Biology.HuxleyMomentEquationsWanted.transport_integral` uses integration by parts
and the zero limits at both infinities to give the transport term. Order zero is handled separately
without requiring integrability of the previous moment. The statement retains nonnegative
rates, time and spatial differentiability, integrability of the moment, binding, time,
spatial and loss terms, and integrability of the previous moment for positive orders.

## Main results

- `WantedExt.Biology.HuxleyMomentEquationsWanted.moment_equation`: the exact moment equation.

Source: G. M. Donovan, "Generalized distribution-moment approximation for kinetic theories
of muscular contraction", Mathematical Biosciences 329 (2020), 108455,
https://doi.org/10.1016/j.mbs.2020.108455, p. 2, §2.1 equation (1) and §2.2 equations (2)–(4).
-/

@[expose] public section

namespace WantedExt.Biology.HuxleyMomentEquationsWanted

open MeasureTheory Filter Topology Domains.Biology.Physiology.HuxleyMoments

private theorem transport_integral (n : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ)
    (hn_space : ∀ x, DifferentiableAt ℝ (fun y => n y t) x)
    (hprevious : k ≠ 0 → Integrable (fun x : ℝ => x ^ (k - 1) * n x t))
    (hspace : Integrable (fun x : ℝ => x ^ k * deriv (fun y => n y t) x))
    (h_bot : Tendsto (fun x : ℝ => x ^ k * n x t) atBot (𝓝 0))
    (h_top : Tendsto (fun x : ℝ => x ^ k * n x t) atTop (𝓝 0)) :
    (∫ x : ℝ, x ^ k * deriv (fun y => n y t) x) =
      -(k : ℝ) * rawMoment n (k - 1) t := by
  by_cases hk : k = 0
  · subst k
    simpa only [pow_zero, one_mul, Nat.cast_zero, neg_zero, zero_mul, sub_self] using!
      integral_of_hasDerivAt_of_tendsto (E := ℝ) (m := (0 : ℝ)) (n := (0 : ℝ))
      (fun x => (hn_space x).hasDerivAt) (by simpa using hspace)
      (by simpa using h_bot) (by simpa using h_top)
  · have hweighted : Integrable (fun x : ℝ => (k : ℝ) * x ^ (k - 1) * n x t) := by
      simpa only [mul_assoc] using (hprevious hk).const_mul (k : ℝ)
    have hparts := integral_mul_deriv_eq_deriv_mul
      (u := fun x : ℝ => x ^ k) (u' := fun x : ℝ => (k : ℝ) * x ^ (k - 1))
      (v := fun x : ℝ => n x t) (v' := fun x : ℝ => deriv (fun y => n y t) x)
      (a' := (0 : ℝ)) (b' := (0 : ℝ))
      (fun x _ => by
        simpa only [Pi.pow_apply, id_eq, mul_one] using! (hasDerivAt_id x).pow k)
      (fun x _ => (hn_space x).hasDerivAt) hspace hweighted h_bot h_top
    simpa [rawMoment, mul_assoc, integral_const_mul] using hparts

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
public theorem moment_equation (n : ℝ → ℝ → ℝ) (v f g : ℝ → ℝ) (k : ℕ) (t : ℝ)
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
      bindingMoment f k - ∫ x : ℝ, x ^ k * (f x + g x) * n x t := by
  have _ := hf
  have _ := hg
  have _ := hn_time
  have _ := hmoment
  have hweighted : ∀ x : ℝ,
      x ^ k * deriv (n x) t - v t * (x ^ k * deriv (fun y => n y t) x) =
        x ^ k * f x - x ^ k * (f x + g x) * n x t := by
    intro x
    calc
      _ = x ^ k * (deriv (n x) t - v t * deriv (fun y => n y t) x) := by ring
      _ = x ^ k * (f x - (f x + g x) * n x t) := by rw [hkinetics x]
      _ = _ := by ring
  have hbalance :
      (∫ x : ℝ, x ^ k * deriv (n x) t) -
        v t * (∫ x : ℝ, x ^ k * deriv (fun y => n y t) x) =
      bindingMoment f k - ∫ x : ℝ, x ^ k * (f x + g x) * n x t := by
    calc
      _ = ∫ x : ℝ, x ^ k * deriv (n x) t -
          v t * (x ^ k * deriv (fun y => n y t) x) := by
        rw [integral_sub htime (hspace.const_mul (v t)), integral_const_mul]
      _ = ∫ x : ℝ, x ^ k * f x - x ^ k * (f x + g x) * n x t :=
        integral_congr_ae (Eventually.of_forall hweighted)
      _ = _ := by rw [integral_sub hbinding hloss]; rfl
  rw [transport_integral n k t hn_space hprevious hspace h_bot h_top] at hbalance
  rw [hinterchange.deriv]
  calc
    _ = (∫ x : ℝ, x ^ k * deriv (n x) t) -
        v t * (-(k : ℝ) * rawMoment n (k - 1) t) := by ring
    _ = _ := hbalance

end WantedExt.Biology.HuxleyMomentEquationsWanted
