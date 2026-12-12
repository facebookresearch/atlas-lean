# The non-equilibrium allele frequency spectrum

**The non-equilibrium allele frequency spectrum** (Kaj and Mugal 2016, Theorem 1,
Eq. (8)).

Let `γ` be a real scaled selection coefficient, `ν ≥ 0` the expected number of new mutations
per generation in the whole population (Kaj and Mugal's `θ`) and `t ≥ 0` a time, in units of
`M` generations for a population of `M` gene copies. For every `M : ℕ` let `ξ M` be a
Wright–Fisher diffusion with selection `γ` started at `1 / M`, and for every `x ∈ [0, 1]` let
`η x` be one started at `x` (`WrightFisherStart`). In the Poisson random field model of a
population of `M` gene copies with no mutation before time `0`, in which mutations arrive at
rate `M ν` per unit time and each follows a path drawn from the law of `ξ M`, let
`𝔼⟨𝒳^M_t, f⟩ = expectedField M ν t (ξ M).μ (ξ M).X f` be the mean of the pairing of `f` with
the random field of derived-allele frequencies at time `t`. Then for every `f` in Kaj and
Mugal's class `𝓕₀` (`IsSpectrumTest f`: `f` measurable and bounded on `[0, 1]`, `f 0 = 0` and
`∫₀¹ y⁻¹ |f y| dy < ∞`; and `f 1 = 0`),

`𝔼⟨𝒳^M_t, f⟩ → ν ω_γ ∫₀¹ f(y) ℙ*_{1-y}(τ₁ ≤ t) π_γ(y) dy` as `M → ∞`,

where `ω_γ = kimuraSlope γ`, `π_γ = afsKernel γ`, the integral is over `y ∈ [0, 1]` with
Lebesgue measure, and `ℙ*_{1-y}(τ₁ ≤ t) = conditionedFixationCDF (η (σ y)).μ (η (σ y)).X t`
(`σ y = 1 - y`) is the probability that the diffusion `η (σ y)`, started at `1 - y` and
conditioned on fixation, has fixed by time `t`.

Kaj and Mugal state the theorem for the diffusion `dξ = γ ξ (1 - ξ) dt + √(ξ (1 - ξ)) dW`;
here it is given by its martingale problem, and the conclusion is for every choice of the
solutions `ξ M` and `η x`. That problem is well posed (Ethier and Kurtz 1986, ch. 10), so both
sides depend only on `γ`, `ν`, `t` and `f`.
