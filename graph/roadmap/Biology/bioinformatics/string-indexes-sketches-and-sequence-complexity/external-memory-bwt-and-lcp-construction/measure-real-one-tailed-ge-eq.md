# Confidence probability of the one-tailed interval for insertions

Let `P` be a
probability measure and `(K, L)` a null model with library mean `μ` and standard deviation
`s > 0`, with `K` Poisson of rate `rate`, and let `δ` be real. Let `C` be a measurable event such
that, whenever `K ≥ 1`, `C` holds exactly when the mean apparent length is at least `μ - δ`, and
such that `P(C | K = 0) = 1 / 2` if `P(K = 0) ≠ 0`. Then `P(C) = confidenceProbOneTailed rate s δ`.

## Sources

- M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 4, Eq. (8), and Corollary 5 (the interval `λ - δ ≤ ℳ`).
