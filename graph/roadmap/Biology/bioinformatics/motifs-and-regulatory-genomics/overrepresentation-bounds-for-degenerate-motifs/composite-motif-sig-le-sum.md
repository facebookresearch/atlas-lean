# Composite Motif sig le sum

For finitely many jointly independent, almost-everywhere measurable real random variables
`X i` and arbitrary real thresholds `k i`, the probability that their sum reaches the sum of
thresholds is at least the product of their individual inclusive upper-tail probabilities.
At `n = 2` this gives the inequality in Lemma 1, not its zero-threshold equality for counts.

If the individual tail probabilities are positive, the composite raw Sig score is at most
the sum of the individual scores. If also `n > 0` and the composite score is `σ`, some
instantiation has score at least `σ / n`. Positivity is required only for the logarithmic
conclusions, and nonemptiness only for the existential conclusion. These are raw scores,
before the practical Bonferroni correction.

## Sources

- J. M. Carlson, A. Chakravarty, R. S. Khetani and R. H. Gross, "Bounded search for de novo identification of degenerate cis-regulatory elements", BMC Bioinformatics 7:254 (2006), Lemmas 1–2, Corollary 1, Equations 4–5 and Theorem 1, https://doi.org/10.1186/1471-2105-7-254. Carlson et al. state the product inequality for independent variables (Corollary 1) and the Sig bounds for motif counts (Lemma 2 and Theorem 1). The positive-tail Sig bounds for arbitrary real variables are derived here.
