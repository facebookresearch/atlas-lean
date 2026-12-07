# Derivative of a binomial weighted sum in the success probability

For every natural number
`n`, `h : ℕ → ℝ` and real `p`, the function `q ↦ ∑_{j=0}^{n} C(n, j) q^j (1 - q)^(n - j) h j` has
derivative `∑_{k < n} (h (k + 1) - h k) n C(n - 1, k) p^k (1 - p)^(n - 1 - k)` at `p`.

## Sources

- derived here, from Abel summation (`ProbabilityTheory.sum_binomial_mul_eq_add_sum_binomTail`) and the derivative of the upper tails (`ProbabilityTheory.hasDerivAt_binomTail`).
