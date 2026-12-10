# Rate of the planner's state

For parameters `P`, fractions `I`, `R` and a transmission rate
`𝓑`, `G = κ ((Î - I) + η (log I - log Î) + υ² (β̄ - 𝓑) + (𝓑 / γ) (R - R̂) (1 - η - R))`, with
`Î = Î(𝓑)` and `R̂ = R̂(𝓑)`. The logarithm is `Real.log` (`log 0 = 0` and `log (-a) = log a`), and
the division `𝓑 / γ` follows Lean's convention `x / 0 = 0`.

## Sources

- S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section III, (12a).
