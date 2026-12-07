# Laplace transform of an exponential variable damped at a hypoexponential time

Let `V`
have the exponential law of rate `1`, so that `E[e^{-θ V}] = 1 / (1 + θ)` for `θ ≥ 0`, let `τ`
have the hypoexponential law with positive pairwise distinct rates `u 0, …, u (n - 1)`
(`n ≥ 1`), let `V` and `τ` be independent, and let `r > 0`. Then for every `θ ≥ 0` the variable
`X = V e^{-r τ}` satisfies

$$\mathbb E\big[e^{-\theta X}\big] = \sum_{i < n} \Big(\prod_{j < n,\ j \ne i}
\frac{u_j}{u_j - u_i}\Big)\, {}_2F_1\Big(1, \frac{u_i}{r}; 1 + \frac{u_i}{r}; -\theta\Big),$$

where `₂F₁(1, s; 1 + s; z) = euler2F1One s z` is given by its Euler integral, which is
Mathlib's `ordinaryHypergeometric 1 s (1 + s) z` for `|z| < 1`
(`ProbabilityTheory.euler2F1One_eq_ordinaryHypergeometric`).

## Sources

- R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Appendix A.1, Equation (A2) (`E[e^{-θ V}] = 1 / (1 + θ)`), and Appendix A.2, Equation (A7) (with `n = k + 1` and `r = λ_{k+1}`).
