# Standard-model false-positive rate for insertions in the null model

Let `P` be a
probability measure and `(K, L)` a null model with library mean `μ` and standard deviation `s > 0`,
with `K` Poisson of rate `coverRate N G (minLength r δ insertion) μ s z`. Let `C` be a measurable
event such that, whenever `K ≥ 1`, `C` holds exactly when the mean apparent length is at least
`μ - δ`, and such that `P(C | K = 0) = 1 / 2` if `P(K = 0) ≠ 0`. Then
`1 - P(C) = falsePositiveStandard N G r μ s δ insertion z`.

## Sources

- M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 4 and Corollary 5.
