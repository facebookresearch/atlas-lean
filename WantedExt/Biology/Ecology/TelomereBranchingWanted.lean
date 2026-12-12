/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.TelomereBranching

/-!
# Malthusian asymptotics of a branching model of telomere length with telomerase activity

Statements about the model of `Domains.Biology.Ecology.TelomereBranching`:

* `exists_meanSemigroup`: the mean semigroup exists and is unique (Proposition 3.2);
* `exists_malthusian`: the Malthusian parameter `λ₀` exists, the same for every active state and
  every finite set of active states (Eq. (8));
* `malthusian_asymptotics`: if `λ₀ > 0` and the exponential moment and decay assumptions hold,
  `e^{-λ₀ t} ψ_t g (c, x)` converges exponentially fast to `η(c, x) ν[g]`, uniformly for
  `|g| ≤ V` (Theorem 4.5).

## Modelling choices

* The mean semigroup is the one characterised by the evolution equation of Proposition 3.2 (the
  branching process is not defined), for the time-homogeneous dynamics of Section 4; its action on
  the unbounded functions `g` with `|g| ≤ V` is the sum over the cell states of the mean numbers of
  cells weighted by `g` (`Domains.Biology.Ecology.TelomereBranching.act`), whose summability is
  part of the conclusion.
* Assumption 4.4 ("`q(i)` decreases to `0`") is read as `q` nonincreasing with limit `0`; the page
  writes `q(i) → 0` only.
* The Malthusian parameter is a given real `λ₀` with `IsMalthusian`; Assumption 4.2 is `λ₀ > 0`
  and Assumption 4.3 is `ExponentialMoment λ₀`.
* The functions `η`, `ν` and the constants are given on all cell states; they are constrained on
  `E` only: `η` is positive on the active states and vanishes on the senescent states, and `ν` is a
  probability measure with `ν Eᶜ = 0`.

## References

* A. Benetos, C. Fritsch, E. Horton, L. Lenotre, S. Toupance and D. Villemonais, *Stochastic
  branching models for the telomeres dynamics in a model including telomerase activity*, Journal
  of Mathematical Biology 91 (2025), 8, <https://doi.org/10.1007/s00285-025-02230-z>; preprint
  arXiv:2407.11453v2: Proposition 3.2, Eq. (8), Theorem 4.5 and Remark 4.8.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.TelomereBranchingWanted

open MeasureTheory Set
open scoped NNReal
open Domains.Biology.Ecology.TelomereBranching

variable {K : ℕ} [NeZero K]

/-- **The mean semigroup.** Under Assumption 3.1 the mean semigroup of the population exists, and
on the cell states `E` it is the unique solution, bounded in time, of the evolution equation.

Source: Benetos et al. (2025), Proposition 3.2. -/
theorem_wanted exists_meanSemigroup (p : Params K) (hb : p.BoundedRates) :
    ∃ ψ, IsMeanSemigroup p ψ ∧ ∀ ψ', IsMeanSemigroup p ψ' →
      ∀ g, BddOnE p g → ∀ t : ℝ≥0, ∀ s ∈ p.E, ψ' t g s = ψ t g s

/-- **The Malthusian parameter.** Under Assumptions 3.1 and 4.1 the infimum `λ₀` of Eq. (8) exists
and does not depend on the active state `(c, a)` nor on the nonempty finite set `F` of active
states.

Source: Benetos et al. (2025), Section 4, Eq. (8) and the sentence after it. -/
theorem_wanted exists_malthusian (p : Params K) (hb : p.BoundedRates) (hreach : p.Reachability)
    (ψ) (hψ : IsMeanSemigroup p ψ) : ∃ lam₀ : ℝ, IsMalthusian p ψ lam₀

/-- **Malthusian asymptotics.** Let the mean semigroup `ψ` of the model satisfy Assumptions 3.1,
4.1 and 4.4, and let `λ₀ > 0` be its Malthusian parameter with the exponential moment of
Assumption 4.3. Then there are a function `η` of the cell states, positive on the active states
and zero on the senescent states, a probability measure `ν` on `E`, the Lyapunov function `V`
of `lyapunov k α` for some `k ≥ 1` and `α > 0`, and constants `C, γ > 0`, such that for every `g`
with `|g| ≤ V` on `E`, `g` is `ν`-integrable, the series defining `ψ_t g` converges, and
`|e^{-λ₀ t} ψ_t g (c, x) - η(c, x) ν[g]| ≤ C e^{-γ t} V(c, x)` for all `t ≥ 0` and `(c, x) ∈ E`.

Source: Benetos et al. (2025), Theorem 4.5. -/
theorem_wanted malthusian_asymptotics (p : Params K) (hb : p.BoundedRates)
    (hreach : p.Reachability) (hdecay : p.TelomeraseDecay) (ψ) (hψ : IsMeanSemigroup p ψ)
    (lam₀ : ℝ) (hlam : IsMalthusian p ψ lam₀) (hpos : 0 < lam₀) (hexp : p.ExponentialMoment lam₀) :
    ∃ (η : Config K × Phase → ℝ) (ν : Measure (Config K × Phase)) (k : ℕ) (α C γ : ℝ),
      1 ≤ k ∧ 0 < α ∧ 0 < C ∧ 0 < γ ∧
      (∀ s ∈ p.E, s.2 = Phase.active → 0 < η s) ∧
      (∀ s ∈ p.E, s.2 = Phase.senescent → η s = 0) ∧
      IsProbabilityMeasure ν ∧ ν p.Eᶜ = 0 ∧
      ∀ g : Config K × Phase → ℝ, (∀ s ∈ p.E, |g s| ≤ p.lyapunov k α s) →
        Integrable g ν ∧ ∀ (t : ℝ≥0), ∀ s ∈ p.E,
          Summable (fun s' : p.E => meanKernel ψ t s s' * g s') ∧
          |Real.exp (-(lam₀ * t)) * act p ψ t g s - η s * ∫ s', g s' ∂ν| ≤
            C * Real.exp (-(γ * t)) * p.lyapunov k α s

end WantedExt.Biology.Ecology.TelomereBranchingWanted
