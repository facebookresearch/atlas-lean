# Solutions of the five-compartment ER-positive breast cancer model

`IsSolution P vM N T I E M` says that normal cells `N`, tumor cells `T`, immune cells `I`,
estrogen `E` and the immunotherapy agent `M`, as functions of the time `t`, solve the model with
parameters `P` and dosing schedule `vM` for `t ≥ 0`: at every `t ≥ 0`,

`N' = N (a₁ - b₁ N) - d₁ T N / (1 + ε T) - l₁ N E (1 - k)`,
`T' = T (a₂ d - b₂ T) - g₁ I T - m_d T + l₁ N E (1 - k)`,
`I' = s + r I T / (o + T) - g₂ I T - m I - l₃ I E / (g + E) · (1 - k) + p_M I M / (j_M + M)`,
`E' = p (1 - k) - θ E`,   `M' = vM(t) - n_M M + χ M I / (ξ + I)`,

the derivatives taken within `[0, ∞)`, so one-sided at `t = 0`. Values at times `t < 0` are not
constrained, `vM` is any real function, the initial values are not part of the predicate, and
the quotients are Lean's division, with `x / 0 = 0`.

## Sources

- H. Akil and N. Idrissi Fatmi, arXiv:2205.11974, Section II, system (1). The one-sided derivative at `t = 0`, the standard notion of a solution on `[0, ∞)`, and Lean's convention `x / 0 = 0` are not stated in the source.
