/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.ConfigurationModelSIRVaccination
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# SIR with degree-dependent vaccination on the configuration model: the limit system

Ferreyra, Jonckheere and Pinasco study the SIR epidemic with vaccination on a configuration-model
random graph with i.i.d. degrees: a susceptible node is infected at rate `r` along each edge to an
infected neighbour, an infected node recovers at rate `γ`, and a susceptible node of degree `k` is
vaccinated at rate `π_t(k) = ξ(k) π_t` for a measurable control `π : [0, T] → [0, ν]`
(`ξ ≡ 1` for uniform and `ξ(k) = k` for acquaintance vaccination); recovered and vaccinated are
absorbing. Their Theorem 1 gives the `n → ∞` limit of the rescaled degree measures of the four
classes, their Proposition 1 closes that limit in the seven unknowns `α`, `θ`, `I`, `V`, `p^S`,
`p^I`, `p^V` of `Domains.Biology.Epidemiology.ConfigurationModelSIRVaccination.IsSolution`, and
their Remark 1 rewrites the closed system through the generating function `ψ` of the initial
degree measure in the case `ξ(k) = a k + b`.

The statements below are those of the closed limit system: it is well posed for every admissible
control (`existsUnique_isSolution`), its escape probabilities are the exponentials (2) of the
source (`isSolution_alpha_theta_eq_exp`), and in the case `ξ(k) = a k + b` the susceptible
proportion and the two coefficients of the system are those of the generating function
(`isSolution_generatingFunction_of_affine`).

Two parts of the source are not stated here.

* **The convergence itself** (Theorem 1): the rescaled degree measures of the susceptible,
  infected, recovered and vaccinated classes converge in distribution, in the Skorokhod space of
  càdlàg paths with values in `M_F(ℕ₀)^4` under the weak topology, to the unique solution of the
  measure-valued system (3). Neither that space of paths nor its topology is available in the
  pinned Mathlib or in this repository.
* **The optimal vaccination strategies** (Propositions 2, 3 and 4): the individually optimal
  control of a node of degree `k` is `ν 1_{[0, τ_k]}`, with `τ_k` increasing in `k` for
  increasing `ξ`, and the centralized optimum is of the same form. Their proofs rest on a
  Hamilton–Jacobi–Bellman equation (12) and on Pontryagin's principle (16) for the individual and
  the social problem respectively, neither of which is set up here.

## References

* E. J. Ferreyra, M. Jonckheere and J. P. Pinasco, *SIR dynamics with vaccination in a large
  configuration model*, Applied Mathematics & Optimization 84(S2) (2021) 1769–1818,
  arXiv:1912.12350v3. Section 2 (the model, the edge-based variables and the escape
  probabilities (2)), Section 3.1 (Theorem 1 and the limit system (3)), Section 3.2
  (Proposition 1, the system (5) and Remark 1 with the system (8)) and Section 4 (the optimal
  control problems).
-/

@[expose] public section

open Set
open Domains.Biology.Epidemiology.ConfigurationModelSIRVaccination

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRVaccinationWanted

/-- **Well-posedness of the closed limit system** (Ferreyra, Jonckheere and Pinasco 2021,
Proposition 1). Under the standing assumptions `Standing` on the initial degree measure `μ^S₀` of
the susceptibles and on the vaccination weight `ξ`, with `r, γ ≥ 0`, for every admissible control
`π` with values in `[0, ν]` and every initial datum `(α₀, θ₀, I₀, V₀, s₀, i₀, v₀)` of the state
region, the closed limit system has a solution on `[0, T]` taking that datum at time `0`, and
every solution taking that datum at time `0` agrees with it on `[0, T]`.

The source states the Cauchy problem for an arbitrary initial datum; it is taken here in the
model's state region `IsInitialDatum`, the region its variables describe: `α₀, θ₀ ∈ (0, 1]` and
the edge proportions in the simplex are what make the right-hand side Lipschitz, and the
nonnegative `I₀` and `V₀` belong to the region although neither `I` nor `V` enters the
right-hand side. The source's horizon is nonnegative; `_hT` records that, and Lean does not need
it, since `Icc 0 T` is empty for `T < 0`.

Source: Ferreyra, Jonckheere and Pinasco (2021), arXiv:1912.12350v3, Section 3.2, Proposition 1
("the right-hand side of the system is Lipschitz and uniformly bounded, and the problem (5) hence
admits a unique solution for any initial datum and any measurable `π : [0, T] → [0, ν]`"). -/
theorem_wanted existsUnique_isSolution (mu0 xi : ℕ → ℝ) (r γ ν T : ℝ)
    (α₀ θ₀ I₀ V₀ s₀ i₀ v₀ : ℝ) (π : ℝ → ℝ) (hst : Standing mu0 xi) (hr : 0 ≤ r) (hγ : 0 ≤ γ)
    (_hT : 0 ≤ T) (hπ : IsAdmissible ν π) (hinit : IsInitialDatum α₀ θ₀ I₀ V₀ s₀ i₀ v₀) :
    ∃ α θ I V pS pI pV : ℝ → ℝ,
      IsSolution mu0 xi r γ π T α θ I V pS pI pV ∧
        α 0 = α₀ ∧ θ 0 = θ₀ ∧ I 0 = I₀ ∧ V 0 = V₀ ∧ pS 0 = s₀ ∧ pI 0 = i₀ ∧ pV 0 = v₀ ∧
        ∀ α' θ' I' V' pS' pI' pV' : ℝ → ℝ,
          IsSolution mu0 xi r γ π T α' θ' I' V' pS' pI' pV' →
          α' 0 = α₀ → θ' 0 = θ₀ → I' 0 = I₀ → V' 0 = V₀ → pS' 0 = s₀ → pI' 0 = i₀ →
          pV' 0 = v₀ →
          EqOn α' α (Icc 0 T) ∧ EqOn θ' θ (Icc 0 T) ∧ EqOn I' I (Icc 0 T) ∧
            EqOn V' V (Icc 0 T) ∧ EqOn pS' pS (Icc 0 T) ∧ EqOn pI' pI (Icc 0 T) ∧
            EqOn pV' pV (Icc 0 T)

/-- **The escape probabilities of the limit system** (Ferreyra, Jonckheere and Pinasco 2021,
Section 2, (2)). Along a solution of the closed limit system started at `α_0 = θ_0 = 1`,

  `α_t = exp(-∫₀ᵗ r p^I_s ds)` and `θ_t = exp(-∫₀ᵗ π_s ds)` for `t ∈ [0, T]`.

In the source these are escape probabilities: a susceptible node of degree `k` has escaped
infection with probability `α_t^k` and vaccination with probability `θ_t^{ξ(k)}`, and the
proportion of susceptible nodes is `S_t = g(α_t, θ_t)`. Those readings belong to its Theorem 1
and are not part of the statement below.

Source: Ferreyra, Jonckheere and Pinasco (2021), arXiv:1912.12350v3, Section 2, (2) and the
paragraph that follows it, with Section 3.1, (3). -/
theorem_wanted isSolution_alpha_theta_eq_exp (mu0 xi : ℕ → ℝ) (r γ ν T : ℝ)
    (π α θ I V pS pI pV : ℝ → ℝ) (hπ : IsAdmissible ν π)
    (hsol : IsSolution mu0 xi r γ π T α θ I V pS pI pV) (hα : α 0 = 1) (hθ : θ 0 = 1) :
    ∀ t ∈ Icc 0 T, α t = Real.exp (-(∫ s in (0 : ℝ)..t, r * pI s)) ∧
      θ t = Real.exp (-(∫ s in (0 : ℝ)..t, π s))

/-- **The limit system through the generating function for `ξ(k) = a k + b`** (Ferreyra,
Jonckheere and Pinasco 2021, Remark 1). Let `ξ(k) = a k + b`, which covers uniform vaccination
(`a = 0`, `b = 1`) and acquaintance vaccination (`a = 1`, `b = 0`), and let `ψ` be the generating
function of the initial degree measure of the susceptibles. Along a solution of the closed limit
system started at `α_0 = θ_0 = 1`, write `β_t = α_t θ_t^a` and `φ_t = θ_t^b`. Then for every
`t ∈ [0, T]`

  `β_t = exp(-∫₀ᵗ (r p^I_s + a π_s) ds)`,   `φ_t = exp(-∫₀ᵗ b π_s ds)`,

the proportion of susceptible nodes is `S_t = g(α_t, θ_t) = φ_t ψ(β_t)`, the right-hand sides of
the equations for `I` and `V` are those of the source's system (8),

  `α_t ∂_α g(α_t, θ_t) = φ_t β_t ψ'(β_t)`,
  `θ_t ∂_θ g(α_t, θ_t) = a φ_t β_t ψ'(β_t) + b φ_t ψ(β_t)`,

and the two coefficients of the equations for the edge proportions depend on the degree law only
through `β ψ''(β) / ψ'(β)`:

  `α_t ∂_αα g(α_t, θ_t) / ∂_α g(α_t, θ_t) = β_t ψ''(β_t) / ψ'(β_t)`,
  `θ_t ∂_αθ g(α_t, θ_t) / ∂_α g(α_t, θ_t) = a β_t ψ''(β_t) / ψ'(β_t) + (a + b)`.

`0 ≤ r` and `0 ≤ p^I_0` are the source's standing signs for the infection rate and for an edge
proportion.

Source: Ferreyra, Jonckheere and Pinasco (2021), arXiv:1912.12350v3, Remark 1 (the quantities
`β_t` and `φ_t`, `S_t = φ_t ψ(β_t)`, and the system (8)). -/
theorem_wanted isSolution_generatingFunction_of_affine (mu0 : ℕ → ℝ) (a b r γ ν T : ℝ)
    (π α θ I V pS pI pV : ℝ → ℝ) (hst : Standing mu0 fun k => a * (k : ℝ) + b)
    (hr : 0 ≤ r) (hπ : IsAdmissible ν π)
    (hsol : IsSolution mu0 (fun k => a * (k : ℝ) + b) r γ π T α θ I V pS pI pV)
    (hα : α 0 = 1) (hθ : θ 0 = 1) (hpI : 0 ≤ pI 0) :
    ∀ t ∈ Icc 0 T, α t * θ t ^ a = Real.exp (-(∫ s in (0 : ℝ)..t, (r * pI s + a * π s))) ∧
      θ t ^ b = Real.exp (-(∫ s in (0 : ℝ)..t, b * π s)) ∧
      g mu0 (fun k => a * (k : ℝ) + b) (α t) (θ t) = θ t ^ b * psi mu0 (α t * θ t ^ a) ∧
      α t * gAlpha mu0 (fun k => a * (k : ℝ) + b) (α t) (θ t) =
        θ t ^ b * (α t * θ t ^ a) * psiDeriv mu0 (α t * θ t ^ a) ∧
      θ t * gTheta mu0 (fun k => a * (k : ℝ) + b) (α t) (θ t) =
        a * (θ t ^ b * (α t * θ t ^ a) * psiDeriv mu0 (α t * θ t ^ a)) +
          b * (θ t ^ b * psi mu0 (α t * θ t ^ a)) ∧
      coeffAlpha mu0 (fun k => a * (k : ℝ) + b) (α t) (θ t) =
        α t * θ t ^ a * psiSecondDeriv mu0 (α t * θ t ^ a) / psiDeriv mu0 (α t * θ t ^ a) ∧
      coeffTheta mu0 (fun k => a * (k : ℝ) + b) (α t) (θ t) =
        a * (α t * θ t ^ a * psiSecondDeriv mu0 (α t * θ t ^ a) /
          psiDeriv mu0 (α t * θ t ^ a)) + (a + b)

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRVaccinationWanted
