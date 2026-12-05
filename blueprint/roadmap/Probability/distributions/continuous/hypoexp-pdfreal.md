# The hypoexponential density

For rates `u 0, …, u (n - 1)`,

$$f_n(x) = \sum_{i < n} \Big(\prod_{j < n,\ j \ne i} \frac{u_j}{u_j - u_i}\Big)\, u_i\,
e^{-u_i x} \quad (x \ge 0), \qquad f_n(x) = 0 \quad (x < 0).$$

For `n ≥ 1` positive pairwise distinct rates it is the density of a sum of `n` independent
exponential variables with rates `u 0, …, u (n - 1)`
(`ProbabilityTheory.hasLaw_sum_hypoexpMeasure`); for `n = 1` it is the exponential density
`u 0 e^{-u 0 x}`. The definition is evaluated at any real rates and any `n` (`f_0 = 0`).

## Sources

- R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Appendix A.2, density of `τ'_{l+1}` (with `n = l + 1`).
