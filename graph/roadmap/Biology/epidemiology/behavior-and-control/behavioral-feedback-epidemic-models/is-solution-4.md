# Solution of the SIRS epidemic population game with a dynamic payoff mechanism

For a
revision protocol `T`, functions `I R q : ℝ → ℝ` and `x : ℝ → Fin n → ℝ`
satisfying on `[0, ∞)`, with one-sided derivatives at `0`,
`İ = (𝓑 (1 - I - R) - σ) I`, `Ṙ = γ I - ω R`, `q̇ = G(I, R, 𝓑)` and `ẋ = V(x, p)`, where
`𝓑 = β ⬝ᵥ x`, `G = (Î - I) + η (log I - log Î) + υ² (β* - 𝓑) + (𝓑 / γ) (R - R̂) (1 - η - R)` with
`Î = η (1 - σ / 𝓑)` and `R̂ = (1 - η) (1 - σ / 𝓑)`, `V` is the mean dynamic of `T`, and the payoff
is `p = q β + r* - c`; and `x(t)` stays in the simplex. The logarithm is `Real.log` (`log 0 = 0`
and `log (-a) = log a`), and division by `0` gives `0`.

## Sources

- N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 1.1 (the model (EDM) and the payoff (1)), Section 1.2 (the model (EPGa)–(EPGd)) and Section 3.2 (the functions `G` and `H` of (9a)–(9b) and the stationary reward `r*`). Requiring `x(t)` to stay in the simplex, where the protocol is defined, is not stated in the cited source.
