# Classical solution of the regularized problem (3.9)

For parameters `P`, a diffusivity
`D`, an exponent `θ`, a regularization `ε` and initial data `m₀`, `p₀`, `v₀`, functions `m`, `p`,
`v` in `C^{2,1}(Ω̄ × [0, ∞))` (`IsC21`) solve the regularized problem when, for `x ∈ Ω` and
`t > 0`,

* `∂ₜm = ∇·(D(m,p,v)∇m - c₁ v/(1+v) m∇v + c₂ m∇p) + λp - γm - ε m^θ`,
* `∂ₜp = εΔp + μp(1 - (m+p) - η₁v) - λp + γm`,
* `∂ₜv = εΔv - αmv - βpv + μ_v v(1-v)`,

with classical derivatives (the divergence is `∑ᵢ ∂ᵢ` of the flux components and
`Δ = ∑ᵢ ∂ᵢ∂ᵢ`) and `m^θ` the real power; when the normal derivatives (`normalDeriv`) of
`m(·, t)`, `p(·, t)`, `v(·, t)` vanish at every frontier point of `Ω` for `t > 0`; and when
`m(·, 0) = m₀`, `p(·, 0) = p₀`, `v(·, 0) = v₀` on `closure Ω`.

## Sources

- N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies repellence", arXiv:2005.01444 (2020), Section 3, (3.9) and Lemma 3.3.
