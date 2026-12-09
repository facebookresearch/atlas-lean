/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIRAsymptotics
public import Domains.Biology.Epidemiology.StochasticSIRChain
public import Mathlib.Probability.Process.HittingTime

@[expose] public section

namespace WantedExt.Biology.StochasticSIRBoundsWanted

open MeasureTheory Filter
open MathlibExt.Biology.Epidemiology
open StochasticSIR
open scoped Topology NNReal

/-- The first time the stochastic SIR epidemic has no infectives, with `⊤` if it never does.
For a positive initial infective count, this is almost surely the source's
`inf {t > 0 | Y(t) = 0}`. The per-pair transmission rate is `β`. -/
noncomputable def epidemicDuration (β γ : ℝ) (N : ℕ) (x₀ : SIRState N) :
    ((ℕ → ℝ) × (ℕ → ℝ)) → WithTop ℝ≥0 :=
  hittingAfter (fun (t : ℝ≥0) ω => sirI (β * N) γ N x₀ ω.1 ω.2 t) {0} 0

/-- **The deterministic Kermack–McKendrick model bounds the general stochastic epidemic.**
In a finite population with a nonrandom initial state, at least one susceptible and one
infective, and no initial recoveries, the deterministic susceptible count is strictly below
its stochastic expectation, and the deterministic recovered count is strictly above its
stochastic expectation, at every positive time. At stochastic extinction, the expected
susceptible count is strictly above the deterministic limit, so the expected number of
initial susceptibles infected is strictly smaller than the deterministic final size.

The source's nontrivial SIR regime has `β > 0` and `γ > 0`: zero transmission prevents the
strict susceptible bound, and zero recovery is the separate SI model. One initial susceptible
is allowed. Under `clockLaw`, `sirS` and `sirR` are the count process with transition rates
`β*x*y` and `γ*y`, equivalent to independent rate-`β` Poisson contacts and independent
rate-`γ` exponential infectious periods, independent of the contacts (Section 1).
Both repository models use transmission divided by `N`, hence the parameter `β * N`.
The deterministic limit is characterized by convergence, as in
`SIR.IsSolution.tendsto_final_size`, which reuses `SIR.IsSolution.final_size`.
Extinction is almost surely finite; `untopD 0` only specifies the value on the null event of
infinite duration. Integrability is included so all displayed integrals are expectations.

R. R. Wilkinson, F. G. Ball and K. J. Sharkey, "The deterministic Kermack–McKendrick model
bounds the general stochastic epidemic", Journal of Applied Probability 53 (2016), 1031–1040,
https://doi.org/10.1017/jpr.2016.62; arXiv:1602.01730, Sections 1–2, Theorem 1, Corollary 1
and Theorem 2, https://doi.org/10.48550/arXiv.1602.01730. -/
public theorem_wanted deterministic_bounds (β γ : ℝ) (N : ℕ) (x₀ : SIRState N)
    (hβ : 0 < β) (hγ : 0 < γ) (hS₀ : 1 ≤ (x₀.1 : ℕ)) (hI₀ : 1 ≤ (x₀.2 : ℕ))
    (hN : (x₀.1 : ℕ) + (x₀.2 : ℕ) = N) (S I R : ℝ → ℝ)
    (hsol : SIR.IsSolution (β * N) γ N S I R)
    (hS : S 0 = (x₀.1 : ℕ)) (hI : I 0 = (x₀.2 : ℕ)) (hR : R 0 = 0) :
    let X := fun (t : ℝ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) =>
      (sirS (β * N) γ N x₀ ω.1 ω.2 t : ℝ)
    let Z := fun (t : ℝ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) =>
      (sirR (β * N) γ N x₀ ω.1 ω.2 t : ℝ)
    let T := epidemicDuration β γ N x₀
    (∀ t : ℝ, 0 < t → Integrable (X t) clockLaw ∧ S t < ∫ ω, X t ω ∂clockLaw) ∧
    (∀ t : ℝ, 0 < t → Integrable (Z t) clockLaw ∧ (∫ ω, Z t ω ∂clockLaw) < R t) ∧
    (∀ᵐ ω ∂clockLaw, T ω ≠ ⊤) ∧
    ∃ Sinf : ℝ, Tendsto S atTop (𝓝 Sinf) ∧
      Integrable (fun ω => X ((T ω).untopD 0 : ℝ≥0) ω) clockLaw ∧
      Sinf < (∫ ω, X ((T ω).untopD 0 : ℝ≥0) ω ∂clockLaw) ∧
      (x₀.1 : ℕ) - (∫ ω, X ((T ω).untopD 0 : ℝ≥0) ω ∂clockLaw) < S 0 - Sinf

end WantedExt.Biology.StochasticSIRBoundsWanted
