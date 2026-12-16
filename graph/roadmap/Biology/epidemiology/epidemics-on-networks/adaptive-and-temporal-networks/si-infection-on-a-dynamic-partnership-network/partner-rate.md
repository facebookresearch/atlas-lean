# Partner-count rate matrix of the binding-site partnership network

For a capacity `n`,
reals `ρ`, `σ`, `μ` and a free-site fraction `F`, `partnerRate n ρ σ μ F` is the square matrix
indexed by the numbers of partners `0, …, n` whose entry `(i, j)` is `ρ F (n - i)` if
`j = i + 1`, `(σ + μ) i` if `i = j + 1`, `-(ρ F (n - i) + (σ + μ) i)` if `j = i`, and `0`
otherwise. In the model, where `ρ`, `F`, `σ` and `μ` are nonnegative, the entry `(i, j)` with
`j ≠ i` is the rate at which an individual with `i` partners moves to `j` partners (the convention
of `ProbabilityTheory.IsRateMatrix`): each of its `n - i` free binding sites becomes occupied at
rate `ρ F`, and each of its `i` occupied sites becomes free at rate `σ + μ`, by separation or by
the death of the partner.

## Sources

- K. Y. Leung, M. Kretzschmar and O. Diekmann, *SI infection on a dynamic partnership network: characterization of R₀*, J. Math. Biol. 71(1) (2015) 1–56, Section 2: the transitions `k → k + 1` at rate `ρ (n - k) F` and `k → k - 1` at rate `(σ + μ) k`. Their matrix `A(F)` there has the rate from `j` to `i` in entry `(i, j)`, so it is the transpose of this one.
