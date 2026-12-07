# Weak solution on `Ω × (0, T)` (Definition 3.1)

For parameters `P`, a diffusivity `D`
and initial data `m₀`, `p₀`, `v₀` integrable on `Ω`, functions `m`, `p`, `v : ℝⁿ → ℝ → ℝ` form
a weak solution on `Q = Ω × (0, T)` when they are almost everywhere nonnegative on `Q`;
`m ∈ L¹((0, T); L²(Ω))` (jointly measurable on `Q`, with `L²(Ω)` slices for almost every `t`
whose norms are integrable over `(0, T)`); `p, v ∈ L^∞(Q)`; `D(m, p, v) ∈ L^∞(Q)`; and there
are weak gradients `Gm` of `√(1 + m)`, `Gp` of `p` and `Gv` of `v` in the sense of `MemL2H1`,
with `√m Gpᵢ, √m Gvᵢ ∈ L²(Q)`, such that every test function `φ` (`IsTestFunction`) satisfies

* `-∫_Q m ∂ₜφ - ∫_Ω m₀ φ(·, 0) = -2∫_Q D(m,p,v) √(1+m) Gm·∇φ + ∫_Q c₁ v/(1+v) m Gv·∇φ` -
  `∫_Q c₂ m Gp·∇φ + ∫_Q (λp - γm) φ`,
* `-∫_Q p ∂ₜφ - ∫_Ω p₀ φ(·, 0) = ∫_Q (μp(1 - (m+p) - η₁v) - λp + γm) φ`,
* `-∫_Q v ∂ₜφ - ∫_Ω v₀ φ(·, 0) = ∫_Q (-αmv - βpv + μ_v v(1-v)) φ`,

where `∂ₜφ` and `∇φ` are classical derivatives and `G·∇φ = ∑ᵢ Gᵢ ∂ᵢφ`.

## Sources

- N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies repellence", arXiv:2005.01444 (2020), Section 3, Definition 3.1 with (3.6)–(3.8).
