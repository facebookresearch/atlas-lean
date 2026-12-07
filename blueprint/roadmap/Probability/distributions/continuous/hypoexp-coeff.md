# Partial-fraction coefficient of the hypoexponential law

For rates `u 0, …, u (n - 1)`
and an index `i < n`,

$$c^{(n)}_i = \prod_{j < n,\ j \ne i} \frac{u_j}{u_j - u_i}.$$

For pairwise distinct rates these are the coefficients of the partial-fraction expansion
`∏_{j < n} u j / (u j + s) = ∑_{i < n} c^{(n)}_i u i / (u i + s)` of the Laplace transform of a sum
of independent exponential variables with these rates. The definition is evaluated at any real
rates; when two rates coincide, Lean's convention `a / 0 = 0` applies to the factor concerned.
