# Storage function of the epidemic part

For parameters `P` and reals `I`, `R` and `𝓑`, the
value `𝒮(I, R, 𝓑) = g(𝓘̂, 𝓘) + (𝓡 - 𝓡̂)² / (2 γ) + υ² (𝓑 - β̄)² / 2` in the scaled variables
`𝓘 = 𝓑 I` and `𝓡 = 𝓑 R`, where `𝓘̂ = η (𝓑 - σ)`, `𝓡̂ = (1 - η) (𝓑 - σ)` and
`g(a, u) = u - a - a log (u / a)` is the Volterra function `volterra`. The logarithm is `Real.log`
(`log 0 = 0` and `log (-a) = log a`), and division by `0` gives `0`.

## Sources

- S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Appendix B, (27).
