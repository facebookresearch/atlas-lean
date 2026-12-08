/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.ThresholdDelayEpidemic

/-!
# Stability of the equilibria of a threshold-delay COVID-19 model

The threshold-delay COVID-19 model with demography of Qesmi and Hammoumi (2021), its equilibria,
the functions `χ` and `W`, the control reproduction number `R_c`, and the counting of endemic
equilibria (Proposition 2 of arXiv:2012.05998) are in
`Domains.Biology.Epidemiology.ThresholdDelayEpidemic`. The statement below collects the local
stability results of its Theorems 3, 4 and 5: the stability of the disease-free equilibrium, the
instability of an endemic equilibrium at which `χ` increases, and the stability of the endemic
equilibrium created by a forward transcritical bifurcation at `R_c = 1`, with the transmission rate
`α` as bifurcation parameter.

## References

* R. Qesmi and A. Hammoumi, "Lifting lockdown control measure assessment: from finite- to
  infinite-dimensional epidemic models for Covid-19", in *Analysis of Infectious Disease Problems
  (Covid-19) and Their Global Impact*, Infosys Science Foundation Series, Springer, Singapore
  (2021), 159–190, doi:10.1007/978-981-16-2450-6_9; preprint arXiv:2012.05998v1, Section 1.7.2.
  Statement numbers here are the preprint's.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ThresholdDelayEpidemicWanted

open Domains.Biology.Epidemiology.ThresholdDelayEpidemic

-- Choices and omissions, with respect to Theorems 3–5 of the preprint:
-- * Theorem 5 also asserts that, for `R_c < 1` close to `1`, an endemic equilibrium at which `χ`
--   decreases is locally asymptotically stable, with a proof "similar to the one of Theorem 4".
--   That clause is not stated: the proof of Theorem 4 bounds the characteristic function at an
--   endemic equilibrium without its term `η ν'(Ã)`, and numerically the clause fails for some
--   admissible parameters with a decreasing `τ`: the characteristic function at the larger
--   endemic equilibrium has roots with positive real part for every `R_c` in `[0.9, 1)` (#17831).
-- * Clause 2 is the argument of the proof of Theorem 5 for the smaller endemic equilibrium: there
--   the characteristic function is negative at `0` and tends to `+∞` along the positive reals.
-- * Theorem 4 assumes `W(Ã) > 0` at the endemic equilibrium. Clause 3 assumes `W > 0` on
--   `(0, ∞)` at `R_c = 1`, the reading of Proposition 2 (i)–(ii) under which the endemic
--   equilibrium is unique (`Params.existsUnique_endemic_near_threshold`); `W(Ã) > 0` alone does
--   not make it stable, by the same parameters with `R_c` slightly above `1` (#17831). The
--   preprint does not name the parameter that moves `R_c`; clause 3 moves the transmission rate
--   `α`, which the lockdown measures act on and which `R_c` is proportional to.
-- * Clause 3 is a case of Theorem 4's statement, whose proof has the gap above. In this case the
--   conclusion follows by continuity: as `a → α`, the endemic equilibrium tends to the
--   disease-free one, the term `η ν'(Ã)` tends to `0`, and the characteristic roots tend to those
--   of the disease-free equilibrium at `R_c = 1` (a simple root `0`, the others in `Re λ < 0`);
--   the root near `0` is real and negative, as the characteristic function is positive at `0`
--   when `W(Ã) > 0`.
/-- **Stability of the equilibria of the threshold-delay COVID-19 model** (Qesmi and Hammoumi
2021; statement numbers of arXiv:2012.05998). Let the parameters `p` be admissible
(`Params.Admissible`: `π_S, d_S, α, N > 0`, `δ, δ₁, μ, d, η ≥ 0`, and `τ ≥ 0` continuously
differentiable), let `R_c` be the control reproduction number (`Params.controlReproductionNumber`)
and `W` the slope factor (`Params.W`). Stability is that of the model's solutions with continuous
histories on `(-∞, 0]` (`Params.IsStable`, `Params.IsLocallyAsymptoticallyStable`). Then:

1. (Theorem 3) If `R_c < 1`, the disease-free equilibrium `(π_S / d_S, 0, 0)` is locally
   asymptotically stable; if `R_c > 1`, it is unstable.
2. (Theorem 5 and its proof) Every endemic equilibrium `(S, A, I)` (an equilibrium with `A > 0`)
   with `W(A) < 0` is unstable. By `Params.hasDerivAt_chi`, `W(A) < 0` means that the endemic
   equilibrium function `Params.chi` has a positive derivative at `A`. Theorem 5 states the
   instability of one of two endemic equilibria, which its proof takes to be the smaller, at which
   `χ` crosses `κ` upward; that proof uses only the sign of this derivative.
3. (Theorem 4) If `R_c = 1` and `W(y) > 0` for every `y > 0`, then there is `ε > 0` such that for
   every transmission rate `a` with `α < a < α + ε`, every endemic equilibrium of the model with
   transmission rate `a` in place of `α` is locally asymptotically stable for that model. Its
   control reproduction number is `a / α > 1` (`Params.controlReproductionNumber_withα`), and for
   `ε` small enough it has exactly one endemic equilibrium
   (`Params.existsUnique_endemic_near_threshold`). -/
theorem_wanted equilibrium_stability (p : Params) (hp : p.Admissible) :
    (p.controlReproductionNumber < 1 → p.IsLocallyAsymptoticallyStable (p.piS / p.dS) 0 0) ∧
    (1 < p.controlReproductionNumber → ¬ p.IsStable (p.piS / p.dS) 0 0) ∧
    (∀ S A I, p.IsEquilibrium S A I → 0 < A → p.W A < 0 → ¬ p.IsStable S A I) ∧
    (p.controlReproductionNumber = 1 → (∀ y, 0 < y → 0 < p.W y) →
      ∃ ε > 0, ∀ a, p.α < a → a < p.α + ε → ∀ S A I,
        ({ p with α := a } : Params).IsEquilibrium S A I → 0 < A →
          ({ p with α := a } : Params).IsLocallyAsymptoticallyStable S A I)

end WantedExt.Biology.Epidemiology.ThresholdDelayEpidemicWanted
