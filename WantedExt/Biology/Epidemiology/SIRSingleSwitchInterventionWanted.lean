/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIRSingleSwitchIntervention

/-!
# Optimality of the single-switch intervention in the SIR model

Ketcheson (2021, Theorem 3) proves that, for the SIR model with a reproduction number
`σ(t) ∈ [0, σ₀]` controlled on a window `[0, T]` and no running cost, maximizing the final
susceptible fraction `x∞(x(T), y(T))` over measurable controls has a unique solution: the
single-switch bang–bang control that keeps `σ = σ₀` until the switching time `t*` and applies
`σ = 0` for the rest of the window.

The model, the final susceptible fraction, admissible controls, controlled trajectories, the
switching time and the single-switch control are those of
`Domains.Biology.Epidemiology.SIRSingleSwitchIntervention`, which also proves the reduction to
`I = ∫₀ᵀ y (σ₀ - σ)`, the uniqueness of the switching time and the optimality of `t*` among
single-switch controls.

## Conventions

* A control is unique only up to its values on a null subset of `[0, T]`, which do not change
  the trajectory; the statement says so.
* Trajectories are controlled trajectories in integral (Carathéodory) form, and the statement
  quantifies over all trajectories with the given control and initial state.

Source: D. I. Ketcheson, *Optimal control of an SIR epidemic through finite-time
non-pharmaceutical intervention*, J. Math. Biol. 83 (2021), Article 7, Section 3, Theorem 3,
Eqs. (15) and (20)–(22), doi:10.1007/s00285-021-01628-9.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SIRSingleSwitchInterventionWanted

open Set MeasureTheory
open MathlibExt.Biology.Epidemiology.SIR Domains.Biology.Epidemiology.SIRSingleSwitchIntervention

/-- **Single-switch optimal intervention maximizing final susceptibles** (Ketcheson 2021,
Theorem 3). Let `γ > 0`, `σ₀ > 0`, `T > 0` and an initial state `x₀ > 0`, `y₀ > 0` with
`x₀ + y₀ ≤ 1`. Let `(S, I, R)` be the uncontrolled SIR trajectory `S' = -γ σ₀ S I`,
`I' = γ σ₀ S I - γ I`, `R' = γ I` with `S(0) = x₀`, `I(0) = y₀`, and let `t*` be the switching
time (`IsSwitchingTime`): `t* = 0` if `x₀ ≤ 1 / (σ₀ (1 - e^{-γ T}))`, and otherwise the unique
`t* ∈ (0, T)` with `S(t*) = 1 / (σ₀ (1 - e^{-γ (T - t*)}))`. Let `(x*, y*)` be a controlled
trajectory on `[0, T]` from `(x₀, y₀)` for the single-switch control
`σ*(t) = σ₀` for `t < t*`, `σ*(t) = 0` for `t* ≤ t ≤ T` (`singleSwitchControl`). Then for every
admissible control `σ` (measurable, `0 ≤ σ(t) ≤ σ₀` for a.e. `t ∈ [0, T]`) and every controlled
trajectory `(x, y)` on `[0, T]` from `(x₀, y₀)` for `σ`:

* `x∞(x(T), y(T)) ≤ x∞(x*(T), y*(T))`, where `x∞(x, y) = -(1/σ₀) W₀(-σ₀ x e^{-σ₀ (x + y)})` is
  the final susceptible fraction (`finalSusceptible`) reached when the epidemic runs on with
  `σ = σ₀` after `T`;
* if equality holds, then `σ(t) = σ*(t)` for almost every `t ∈ [0, T]`.

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 3, Theorem 3, Eqs. (15) and (20)–(22). -/
theorem_wanted singleSwitchControl_isUniqueOptimal {γ σ₀ T x₀ y₀ tstar : ℝ}
    {S I R xs ys σ x y : ℝ → ℝ} (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (hT : 0 < T) (hx₀ : 0 < x₀)
    (hy₀ : 0 < y₀) (hxy : x₀ + y₀ ≤ 1) (h : IsSolution (γ * σ₀) γ 1 S I R) (hS : S 0 = x₀)
    (hI : I 0 = y₀) (ht : IsSwitchingTime σ₀ γ T S tstar)
    (hs : IsControlledSolution γ T (singleSwitchControl σ₀ tstar) xs ys) (hxs : xs 0 = x₀)
    (hys : ys 0 = y₀) (hσ : IsAdmissibleControl σ₀ T σ) (hc : IsControlledSolution γ T σ x y)
    (hx : x 0 = x₀) (hy : y 0 = y₀) :
    finalSusceptible σ₀ (x T) (y T) ≤ finalSusceptible σ₀ (xs T) (ys T) ∧
      (finalSusceptible σ₀ (x T) (y T) = finalSusceptible σ₀ (xs T) (ys T) →
        ∀ᵐ t, t ∈ Icc 0 T → σ t = singleSwitchControl σ₀ tstar t)

end WantedExt.Biology.Epidemiology.SIRSingleSwitchInterventionWanted
