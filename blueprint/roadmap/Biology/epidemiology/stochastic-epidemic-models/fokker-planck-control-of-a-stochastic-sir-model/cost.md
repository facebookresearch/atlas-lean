# Cost functional

For an intervention cost `ℓ`, a terminal penalty `K`, a running penalty
`G` (`G t x = G(x, t)`), a set `Ω ⊆ ℝ²`, a final time `T`, a density `f` and a control `U`,
`J(f, U) = ∫₀ᵀ ℓ(U(t)) dt + ∫_Ω K(x) f(x, T) dx + ∫₀ᵀ ∫_Ω G(x, t) f(x, t) dx dt`.

## Sources

- C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics", arXiv:2601.20181, Section 2, (12).
