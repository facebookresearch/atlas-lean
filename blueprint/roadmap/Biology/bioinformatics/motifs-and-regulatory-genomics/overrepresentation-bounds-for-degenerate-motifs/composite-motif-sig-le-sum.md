# Composite Motif sig le sum

For finitely many jointly independent, almost-everywhere measurable real random variables
`X i` and arbitrary real thresholds `k i`, the probability that their sum reaches the sum of
thresholds is at least the product of their individual inclusive upper-tail probabilities.
The two-variable lemma is the instance `n = 2`.

If the individual tail probabilities are positive, the composite raw Sig score is at most
the sum of the individual scores. If also `n > 0` and the composite score is `σ`, some
instantiation has score at least `σ / n`. Positivity is required only for the logarithmic
conclusions, and nonemptiness only for the existential conclusion. These are raw scores,
before the practical Bonferroni correction.

For Poisson motif occurrence counts `C i : Ω → ℕ` with laws `poissonMeasure (r i)` and
observed counts `c i`, take `X i ω = (C i ω : ℝ)` and `k i = (c i : ℝ)`. The laws supply
almost-everywhere measurability and identify the individual probabilities with
`poissonTailProbability (r i) (c i)`. No Poisson assumption restricts the general bound.

## Sources

- J. M. Carlson, A. Chakravarty, R. S. Khetani and R. H. Gross, "Bounded search for de novo identification of degenerate cis-regulatory elements", BMC Bioinformatics 7:254 (2006), Lemmas 1–2, Corollary 1, Equations 4–5 and Theorem 1, https://doi.org/10.1186/1471-2105-7-254.
