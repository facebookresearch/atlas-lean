/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Numerical.PeriodicUpwindDiffusion

@[expose] public section

open Set

namespace MathlibExt.Analysis.Numerical

/-- **Periodic upwind–diffusion scheme.** On `N ≥ 2` periodic nodes with positive
`ℓ, T, dx, dt` and `N * dx = ℓ`, let `a, D ≥ 0`, `ν = a * dt / dx`, and
`μ = D * dt / dx ^ 2`. Under `ν + 2 * μ ≤ 1`, the coefficients of
`periodicUpwindDiffusionStep` are nonnegative and sum to one. The step preserves
nonnegative data, every interval containing the old nodal values (hence their
minimum and maximum), and their sum. For `D = 0` it is the periodic upwind step.

For a classical `ℓ`-periodic solution of `uₜ + a uₓ = D uₓₓ`, assume `C²` time
traces on `[0, T]`, `C⁴` spatial lifts, and uniform bounds `Btt, Bxx, B4` on
`|uₜₜ|, |uₓₓ|, |uₓₓₓₓ|`. Time derivatives are taken within the closed interval,
and the indicated derivatives are jointly continuous on the cylinder, including
both time endpoints.
The exact values `w n j = u (j.val * dx) (n * dt)` are nodal samples. The finite-function
norm is the maximum absolute nodal error. With initial error at most `ε₀ ≥ 0`,
the local defect is at most `dt * C`, the error grows by at most `dt * C` per
step, and the error at `n * dt ≤ T` is at most `ε₀ + T * C`, where
`C = (dt * Btt + a * dx * Bxx + D * dx ^ 2 * B4 / 6) / 2`. The recurrence and
local estimates apply only to steps whose next time is at most `T`.

Sources: L. R. Hellevik, *Numerical Methods for Engineers*, NTNU, §7.3,
Equations (7.18)–(7.21), https://leifh.folk.ntnu.no/teaching/tkt4140/;
*Numerical Methods I*, University of Münster, Chapter 2, §2.2, upwind schemes
and CFL condition (2.7),
https://www.uni-muenster.de/imperia/md/content/physik_tp/lectures/ws2016-2017/num_methods_i/advection.pdf.
-/
theorem_wanted periodic_upwind_diffusion_scheme_properties {N : ℕ} [NeZero N]
    (hN : 2 ≤ N) {ℓ T dx dt a D : ℝ}
    (hℓ : 0 < ℓ) (hT : 0 < T) (hdx : 0 < dx) (hdt : 0 < dt)
    (hgrid : (N : ℝ) * dx = ℓ) (ha : 0 ≤ a) (hD : 0 ≤ D) :
    let ν := a * dt / dx
    let μ := D * dt / dx ^ 2
    let t (n : ℕ) := (n : ℝ) * dt
    ∀ (hcfl : ν + 2 * μ ≤ 1),
    (0 ≤ ν ∧ 0 ≤ μ ∧ 0 ≤ 1 - ν - 2 * μ ∧ 0 ≤ ν + μ ∧
      (1 - ν - 2 * μ) + (ν + μ) + μ = 1) ∧
    (∀ z : ZMod N → ℝ, (∀ j, 0 ≤ z j) →
      ∀ j, 0 ≤ periodicUpwindDiffusionStep ν μ z j) ∧
    (∀ lo hi (z : ZMod N → ℝ), (∀ j, z j ∈ Icc lo hi) →
      ∀ j, periodicUpwindDiffusionStep ν μ z j ∈ Icc lo hi) ∧
    (∀ z : ZMod N → ℝ,
      ∑ j, periodicUpwindDiffusionStep ν μ z j = ∑ j, z j) ∧
    (D = 0 → ∀ (z : ZMod N → ℝ) (j : ZMod N),
      periodicUpwindDiffusionStep ν μ z j = (1 - ν) * z j + ν * z (j - 1)) ∧
    (∀ (u : ℝ → ℝ → ℝ) (v : ℕ → ZMod N → ℝ) (Btt Bxx B4 ε₀ : ℝ)
      (hε₀ : 0 ≤ ε₀)
      (hperiod : ∀ t ∈ Icc 0 T, Function.Periodic (fun x => u x t) ℓ)
      (htime : ∀ x, ContDiffOn ℝ 2 (u x) (Icc 0 T))
      (hspace : ∀ t ∈ Icc 0 T, ContDiff ℝ 4 (fun x => u x t))
      (htime_cont : ∀ k : ℕ, k ≤ 2 →
        ContinuousOn (fun p : ℝ × ℝ => iteratedDerivWithin k (u p.1) (Icc 0 T) p.2)
          (univ ×ˢ Icc 0 T))
      (hspace_cont : ∀ k : ℕ, k ≤ 4 →
        ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun x => u x p.2) p.1)
          (univ ×ˢ Icc 0 T))
      (hpde : ∀ x t, t ∈ Icc 0 T → derivWithin (u x) (Icc 0 T) t +
        a * deriv (fun y => u y t) x = D * iteratedDeriv 2 (fun y => u y t) x)
      (htt : ∀ x t, t ∈ Icc 0 T → |iteratedDerivWithin 2 (u x) (Icc 0 T) t| ≤ Btt)
      (hxx : ∀ x t, t ∈ Icc 0 T → |iteratedDeriv 2 (fun y => u y t) x| ≤ Bxx)
      (hx4 : ∀ x t, t ∈ Icc 0 T → |iteratedDeriv 4 (fun y => u y t) x| ≤ B4),
      let w (n : ℕ) (j : ZMod N) := u ((j.val : ℝ) * dx) (t n)
      let E (n : ℕ) := ‖v n - w n‖
      let C := (dt * Btt + a * dx * Bxx + D * dx ^ 2 * B4 / 6) / 2
      ∀ (hstep : ∀ n, t (n + 1) ≤ T →
          v (n + 1) = periodicUpwindDiffusionStep ν μ (v n)) (hinit : E 0 ≤ ε₀),
      (∀ n, t (n + 1) ≤ T →
        ‖w (n + 1) - periodicUpwindDiffusionStep ν μ (w n)‖ ≤ dt * C) ∧
      (∀ n, t (n + 1) ≤ T → E (n + 1) ≤ E n + dt * C) ∧
      (∀ n, t n ≤ T → E n ≤ ε₀ + T * C))

end MathlibExt.Analysis.Numerical
