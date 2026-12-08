# Abel summation of a binomial weighted sum

For every natural number `n`, real `p` and
`h : ℕ → ℝ`,
`∑_{j=0}^{n} C(n, j) p^j (1 - p)^(n - j) h j = h 0 + ∑_{k < n} (h (k + 1) - h k) T(k + 1)`,
where `T(m) = ∑_{m ≤ j ≤ n} C(n, j) p^j (1 - p)^(n - j)` is `ProbabilityTheory.binomTail n m p`,
the upper tail `P(Bin(n, p) ≥ m)` for `p ∈ [0, 1]`.

## Sources

- derived here, by summation by parts.
