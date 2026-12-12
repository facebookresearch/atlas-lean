/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The large-graph limit of SIR with degree-dependent vaccination on the configuration model

Ferreyra, Jonckheere and Pinasco study the SIR epidemic with vaccination on a configuration-model
random graph on `n` nodes with i.i.d. degrees. A susceptible node is infected at rate `r` along
each edge to an infected neighbour, an infected node recovers at rate `γ`, and a susceptible node
of degree `k` is vaccinated at rate `π_t(k) = ξ(k) π_t`, where the control `π` is measurable with
values in `[0, ν]`; recovered and vaccinated are absorbing. Their Theorem 1 identifies the
`n → ∞` limit of the four rescaled degree measures, and their Proposition 1 closes that limit in
seven scalar unknowns

* `α` and `θ`, the probabilities that a given edge has not transmitted the disease and that a
  node of vaccination weight `1` is not yet vaccinated, so that a susceptible node of degree `k`
  has escaped infection with probability `α^k` and vaccination with probability `θ^{ξ(k)}`;
* `I` and `V`, the proportions of infected and of vaccinated nodes;
* `p^S`, `p^I` and `p^V`, the proportions of the edges at susceptible nodes whose other end is
  susceptible, infected and vaccinated (the remaining proportion `p^R = 1 - p^S - p^I - p^V` is
  not a variable of the system).

This file carries the data of that limit: the function

  `g(α, θ) = ∑_k μ^S₀(k) α^k θ^{ξ(k)}`

of the initial degree measure `μ^S₀` of the susceptibles (`g`), its partial derivatives (`gAlpha`,
`gAlphaAlpha`, `gTheta`, `gAlphaTheta`), the two coefficients `α ∂_αα g / ∂_α g` (`coeffAlpha`)
and `θ ∂_αθ g / ∂_α g` (`coeffTheta`) through which the degree law enters the equations for the
edge proportions, the admissible controls (`IsAdmissible`), the standing assumptions on the
degree measure (`Standing`), the state region of an initial datum (`IsInitialDatum`), the limit
system itself in integrated (Carathéodory) form (`IsSolution`), and the generating function
`ψ(z) = ∑_k μ^S₀(k) z^k` of the initial degree measure (`psi`, `psiDeriv`, `psiSecondDeriv`).

The proportion of susceptible nodes is not a variable of the system either: it is
`S_t = g(α_t, θ_t)`, by the first equation of the source's limit system (3).

## The equation for `p^S`

The source displays the equation for `p^S` more than once, and the displays disagree:

* system (5) of Proposition 1 reads
  `ṗ^S = r p^I p^S (1 - α ∂_αα g / ∂_α g) - π p^S + θ π p^S ∂_αθ g / ∂_α g`;
* system (8) of Remark 1, the case `ξ(k) = a k + b` written through the generating function,
  reads `ṗ^S = (1 - β ψ''(β) / ψ'(β)) p^S r p^I - π p^S (a + b) - π p^S a β ψ''(β) / ψ'(β)`;
* Section 4.1 repeats the system as (10), in a third form again.

`IsSolution` uses the form of (8), written for a general `ξ` as

  `ṗ^S = r p^I p^S (1 - α ∂_αα g / ∂_α g) - π p^S θ ∂_αθ g / ∂_α g`,

which is the one that specializes to (8): for `ξ(k) = a k + b`,
`α ∂_αα g / ∂_α g = β ψ''(β) / ψ'(β)` and `θ ∂_αθ g / ∂_α g = a β ψ''(β) / ψ'(β) + a + b`, with
`β = α θ^a` (`ConfigurationModelSIRVaccinationWanted.isSolution_generatingFunction_of_affine`).
It is also the one compatible with the source's own equations for `p^I` and `p^V` in (5) and
with `p^S + p^I + p^R + p^V = 1`, which the definitions of those four proportions force.

## References

* E. J. Ferreyra, M. Jonckheere and J. P. Pinasco, *SIR dynamics with vaccination in a large
  configuration model*, Applied Mathematics & Optimization 84(S2) (2021) 1769–1818,
  arXiv:1912.12350v3. Section 2 (the model, the edge-based variables and the escape
  probabilities (2)), Section 3.1 (Theorem 1 and the limit system (3)), Section 3.2 (the
  function `g` (4), Proposition 1 and the system (5), and Remark 1 with the system (8)).
-/

@[expose] public section

open Set

namespace Domains.Biology.Epidemiology.ConfigurationModelSIRVaccination

/-! ### The generating function of the initial degree measure of the susceptibles -/

/-- **The function `g` of the limit system.** `g(α, θ) = ∑_{k ∈ ℕ₀} μ^S₀(k) α^k θ^{ξ(k)}`, for the
initial degree measure `μ^S₀` of the susceptible nodes and the vaccination weight `ξ`; the real
power is `Real.rpow`. In the source, a susceptible node of degree `k` has escaped infection with
probability `α_t^k` and vaccination with probability `θ_t^{ξ(k)}`, and `g(α_t, θ_t)` is the
proportion `S_t` of susceptible nodes at time `t`; that reading is the content of its Theorem 1,
which this repository does not state.
Source: Ferreyra, Jonckheere and Pinasco (2021), arXiv:1912.12350v3, Section 3.2, (4). -/
noncomputable def g (mu0 xi : ℕ → ℝ) (α θ : ℝ) : ℝ :=
  ∑' k : ℕ, mu0 k * α ^ k * θ ^ (xi k)

/-- **The partial derivative `∂_α g`.**
`∂_α g(α, θ) = ∑_{k ≥ 1} μ^S₀(k) k α^{k-1} θ^{ξ(k)}`, summed here over `k + 1` for `k ∈ ℕ₀`.
In the source, `α ∂_α g(α_t, θ_t)` is the proportion `N^S_t` of half-edges at susceptible nodes.
Source: Ferreyra, Jonckheere and Pinasco (2021), arXiv:1912.12350v3, Section 3.2 (the partial
derivatives of (4), and (6)). -/
noncomputable def gAlpha (mu0 xi : ℕ → ℝ) (α θ : ℝ) : ℝ :=
  ∑' k : ℕ, mu0 (k + 1) * ((k : ℝ) + 1) * α ^ k * θ ^ (xi (k + 1))

/-- **The partial derivative `∂_αα g`.**
`∂_αα g(α, θ) = ∑_{k ≥ 2} μ^S₀(k) k (k - 1) α^{k-2} θ^{ξ(k)}`, summed here over `k + 2` for
`k ∈ ℕ₀`.
Source: Ferreyra, Jonckheere and Pinasco (2021), arXiv:1912.12350v3, Section 3.2 (the partial
derivatives of (4)). -/
noncomputable def gAlphaAlpha (mu0 xi : ℕ → ℝ) (α θ : ℝ) : ℝ :=
  ∑' k : ℕ, mu0 (k + 2) * (((k : ℝ) + 2) * ((k : ℝ) + 1)) * α ^ k * θ ^ (xi (k + 2))

/-- **The partial derivative `∂_θ g`.**
`∂_θ g(α, θ) = ∑_{k ∈ ℕ₀} μ^S₀(k) ξ(k) α^k θ^{ξ(k)-1}`.
Source: Ferreyra, Jonckheere and Pinasco (2021), arXiv:1912.12350v3, Section 3.2 (the partial
derivatives of (4)). -/
noncomputable def gTheta (mu0 xi : ℕ → ℝ) (α θ : ℝ) : ℝ :=
  ∑' k : ℕ, mu0 k * xi k * α ^ k * θ ^ (xi k - 1)

/-- **The partial derivative `∂_αθ g`.**
`∂_αθ g(α, θ) = ∑_{k ≥ 1} μ^S₀(k) k ξ(k) α^{k-1} θ^{ξ(k)-1}`, summed here over `k + 1` for
`k ∈ ℕ₀`.
Source: Ferreyra, Jonckheere and Pinasco (2021), arXiv:1912.12350v3, Section 3.2 (the partial
derivatives of (4)). -/
noncomputable def gAlphaTheta (mu0 xi : ℕ → ℝ) (α θ : ℝ) : ℝ :=
  ∑' k : ℕ, mu0 (k + 1) * ((k : ℝ) + 1) * xi (k + 1) * α ^ k * θ ^ (xi (k + 1) - 1)

/-- **The infection coefficient of the limit system.** `α ∂_αα g(α, θ) / ∂_α g(α, θ)`, the size
bias through which the degree law enters the equations for the edge proportions (Lean's
`x / 0 = 0` where `∂_α g(α, θ) = 0`).
Source: Ferreyra, Jonckheere and Pinasco (2021), arXiv:1912.12350v3, Section 3.2, (5). -/
noncomputable def coeffAlpha (mu0 xi : ℕ → ℝ) (α θ : ℝ) : ℝ :=
  α * gAlphaAlpha mu0 xi α θ / gAlpha mu0 xi α θ

/-- **The vaccination coefficient of the limit system.** `θ ∂_αθ g(α, θ) / ∂_α g(α, θ)`, through
which the vaccination weight `ξ` enters the equations for the edge proportions (Lean's
`x / 0 = 0` where `∂_α g(α, θ) = 0`).
Source: Ferreyra, Jonckheere and Pinasco (2021), arXiv:1912.12350v3, Section 3.2, (5). -/
noncomputable def coeffTheta (mu0 xi : ℕ → ℝ) (α θ : ℝ) : ℝ :=
  θ * gAlphaTheta mu0 xi α θ / gAlpha mu0 xi α θ

/-! ### The data of the control problem -/

/-- **Admissible vaccination control.** `π` is Borel measurable with values in `[0, ν]`; the
source takes it on `[0, T]`, and a control on `[0, T]` is extended here to all of `ℝ`.
Source: Ferreyra, Jonckheere and Pinasco (2021), arXiv:1912.12350v3, Section 2 (the vaccination
rate `π_t(k) = ξ(k) π_t`) and Section 3.2, Proposition 1. -/
structure IsAdmissible (ν : ℝ) (π : ℝ → ℝ) : Prop where
  /-- The control is Borel measurable. -/
  measurable : Measurable π
  /-- The control takes values in `[0, ν]`. -/
  mem : ∀ t, π t ∈ Icc 0 ν

/-- **Standing assumptions on the degree measure and the vaccination weight.** The initial degree
measure `μ^S₀` of the susceptibles and the vaccination weight `ξ` are nonnegative, `μ^S₀` is
summable with a finite fifth moment, `μ^S₀ ξ` is summable, some susceptible node has positive
degree, and `μ^S₀ χ ξ` is summable (`χ(k) = k`).

The source assumes the first four: the moment bound `⟨μ₀, 1 + χ⁵⟩ ≤ A` of the proof of its
Theorem 1, the bound on `ξ` of its Section 2, and `N^S = α ∂_α g > 0`, without which its edge
proportions are not defined. The source does not state the summability of `μ^S₀ χ ξ`; it is
assumed here because `∂_αθ g`, which the coefficients of the system divide by `∂_α g`, is
infinite without it.
Source: Ferreyra, Jonckheere and Pinasco (2021), arXiv:1912.12350v3, Section 2 (the degree law,
the edge proportions and the standing assumption on `ξ`) and Section 7 (the moment bound
`⟨μ₀, 1 + χ⁵⟩ ≤ A` in the proof of Theorem 1). -/
structure Standing (mu0 xi : ℕ → ℝ) : Prop where
  /-- The initial degree measure of the susceptibles is nonnegative. -/
  mu0_nonneg : ∀ k, 0 ≤ mu0 k
  /-- The vaccination weight is nonnegative. -/
  xi_nonneg : ∀ k, 0 ≤ xi k
  /-- The initial degree measure is finite. -/
  summable : Summable mu0
  /-- The initial degree measure has a finite fifth moment. -/
  summable_fifth : Summable fun k => mu0 k * (k : ℝ) ^ 5
  /-- The vaccination weight is integrable against the initial degree measure. -/
  summable_xi : Summable fun k => mu0 k * xi k
  /-- The vaccination weight is integrable against the size-biased initial degree measure. The
  source does not state this. -/
  summable_mul_xi : Summable fun k => mu0 k * (k : ℝ) * xi k
  /-- Some susceptible node has positive degree. -/
  exists_pos : ∃ k, 0 < mu0 (k + 1)

/-- **An initial datum of the limit system.** The escape probabilities `α₀` and `θ₀` lie in
`(0, 1]`, the proportions `I₀` and `V₀` of infected and vaccinated nodes are nonnegative, and the
edge proportions `s₀`, `i₀`, `v₀` are nonnegative with `s₀ + i₀ + v₀ ≤ 1`, the remaining
proportion being that of the edges from a susceptible to a recovered node. The fluid limit itself
starts at `α₀ = θ₀ = 1`.
Source: Ferreyra, Jonckheere and Pinasco (2021), arXiv:1912.12350v3, Section 2 (the edge
proportions and the escape probabilities (2)) and Section 3.2, Proposition 1 (the Cauchy
problem). -/
structure IsInitialDatum (α₀ θ₀ I₀ V₀ s₀ i₀ v₀ : ℝ) : Prop where
  /-- The initial probability of having escaped infection lies in `(0, 1]`. -/
  alpha_mem : α₀ ∈ Ioc 0 1
  /-- The initial probability of having escaped vaccination lies in `(0, 1]`. -/
  theta_mem : θ₀ ∈ Ioc 0 1
  /-- The initial proportion of infected nodes is nonnegative. -/
  infected_nonneg : 0 ≤ I₀
  /-- The initial proportion of vaccinated nodes is nonnegative. -/
  vaccinated_nonneg : 0 ≤ V₀
  /-- The initial proportion of edges to a susceptible node is nonnegative. -/
  edgeS_nonneg : 0 ≤ s₀
  /-- The initial proportion of edges to an infected node is nonnegative. -/
  edgeI_nonneg : 0 ≤ i₀
  /-- The initial proportion of edges to a vaccinated node is nonnegative. -/
  edgeV_nonneg : 0 ≤ v₀
  /-- The three proportions leave room for the edges to a recovered node. -/
  edge_sum_le : s₀ + i₀ + v₀ ≤ 1

/-! ### The limit system -/

/-- **A solution of the limit system.** On `[0, T]`, for the infection rate `r`, the recovery
rate `γ` and the control `π`, the seven functions `α`, `θ`, `I`, `V`, `p^S`, `p^I`, `p^V` are
continuous and solve, in the integrated (Carathéodory) sense,

  `α' = -r p^I α`,
  `θ' = -π θ`,
  `I' = -γ I + r p^I α ∂_α g(α, θ)`,
  `V' = π θ ∂_θ g(α, θ)`,
  `(p^S)' = r p^I p^S (1 - α ∂_αα g(α, θ) / ∂_α g(α, θ)) - π p^S θ ∂_αθ g(α, θ) / ∂_α g(α, θ)`,
  `(p^I)' = -γ p^I + r p^I p^S α ∂_αα g(α, θ) / ∂_α g(α, θ) - r p^I (1 - p^I)`,
  `(p^V)' = r p^I p^V + π p^S θ ∂_αθ g(α, θ) / ∂_α g(α, θ)`.

No initial condition is imposed. The module documentation says which of the source's three
displays of the equation for `p^S` this is.
Source: Ferreyra, Jonckheere and Pinasco (2021), arXiv:1912.12350v3, Section 3.2, Proposition 1
and the system (5), with Remark 1 and the system (8) for the equation for `p^S`. -/
structure IsSolution (mu0 xi : ℕ → ℝ) (r γ : ℝ) (π : ℝ → ℝ) (T : ℝ)
    (α θ I V pS pI pV : ℝ → ℝ) : Prop where
  /-- The probability of having escaped infection is continuous. -/
  continuousOn_alpha : ContinuousOn α (Icc 0 T)
  /-- The probability of having escaped vaccination is continuous. -/
  continuousOn_theta : ContinuousOn θ (Icc 0 T)
  /-- The proportion of infected nodes is continuous. -/
  continuousOn_infected : ContinuousOn I (Icc 0 T)
  /-- The proportion of vaccinated nodes is continuous. -/
  continuousOn_vaccinated : ContinuousOn V (Icc 0 T)
  /-- The proportion of edges to a susceptible node is continuous. -/
  continuousOn_edgeS : ContinuousOn pS (Icc 0 T)
  /-- The proportion of edges to an infected node is continuous. -/
  continuousOn_edgeI : ContinuousOn pI (Icc 0 T)
  /-- The proportion of edges to a vaccinated node is continuous. -/
  continuousOn_edgeV : ContinuousOn pV (Icc 0 T)
  /-- Integrated equation for the probability of having escaped infection. -/
  alpha_eq : ∀ t ∈ Icc 0 T, α t = α 0 + ∫ s in (0 : ℝ)..t, -(r * pI s * α s)
  /-- Integrated equation for the probability of having escaped vaccination. -/
  theta_eq : ∀ t ∈ Icc 0 T, θ t = θ 0 + ∫ s in (0 : ℝ)..t, -(π s * θ s)
  /-- Integrated equation for the proportion of infected nodes. -/
  infected_eq : ∀ t ∈ Icc 0 T, I t = I 0 +
    ∫ s in (0 : ℝ)..t, (-γ * I s + r * pI s * α s * gAlpha mu0 xi (α s) (θ s))
  /-- Integrated equation for the proportion of vaccinated nodes. -/
  vaccinated_eq : ∀ t ∈ Icc 0 T, V t = V 0 +
    ∫ s in (0 : ℝ)..t, π s * θ s * gTheta mu0 xi (α s) (θ s)
  /-- Integrated equation for the proportion of edges to a susceptible node. -/
  edgeS_eq : ∀ t ∈ Icc 0 T, pS t = pS 0 +
    ∫ s in (0 : ℝ)..t, (r * pI s * pS s * (1 - coeffAlpha mu0 xi (α s) (θ s)) -
      π s * pS s * coeffTheta mu0 xi (α s) (θ s))
  /-- Integrated equation for the proportion of edges to an infected node. -/
  edgeI_eq : ∀ t ∈ Icc 0 T, pI t = pI 0 +
    ∫ s in (0 : ℝ)..t, (-γ * pI s + r * pI s * pS s * coeffAlpha mu0 xi (α s) (θ s) -
      r * pI s * (1 - pI s))
  /-- Integrated equation for the proportion of edges to a vaccinated node. -/
  edgeV_eq : ∀ t ∈ Icc 0 T, pV t = pV 0 +
    ∫ s in (0 : ℝ)..t, (r * pI s * pV s + π s * pS s * coeffTheta mu0 xi (α s) (θ s))

/-! ### The generating function of the initial degree measure -/

/-- **The generating function of the initial degree measure of the susceptibles.**
`ψ(z) = ∑_{k ∈ ℕ₀} μ^S₀(k) z^k`.
Source: Ferreyra, Jonckheere and Pinasco (2021), arXiv:1912.12350v3, Section 2 (the probability
generating function) and Remark 1. -/
noncomputable def psi (mu0 : ℕ → ℝ) (z : ℝ) : ℝ := ∑' k : ℕ, mu0 k * z ^ k

/-- **The derivative of the generating function.**
`ψ'(z) = ∑_{k ≥ 1} μ^S₀(k) k z^{k-1}`, summed here over `k + 1` for `k ∈ ℕ₀`.
Source: Ferreyra, Jonckheere and Pinasco (2021), arXiv:1912.12350v3, Remark 1. -/
noncomputable def psiDeriv (mu0 : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, mu0 (k + 1) * ((k : ℝ) + 1) * z ^ k

/-- **The second derivative of the generating function.**
`ψ''(z) = ∑_{k ≥ 2} μ^S₀(k) k (k - 1) z^{k-2}`, summed here over `k + 2` for `k ∈ ℕ₀`.
Source: Ferreyra, Jonckheere and Pinasco (2021), arXiv:1912.12350v3, Remark 1. -/
noncomputable def psiSecondDeriv (mu0 : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, mu0 (k + 2) * (((k : ℝ) + 2) * ((k : ℝ) + 1)) * z ^ k

end Domains.Biology.Epidemiology.ConfigurationModelSIRVaccination
