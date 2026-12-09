# Joint law of a de novo mutation count and its phased part

For a rate `λ` (`lam`) in
`ℝ≥0` and a phasing probability `p` in `[0, 1]`, the law of the pair `(X, Y)`, where `X ~ Po(λ)`
is the number of de novo mutations of one parental origin in a proband and `Y` is the number of
them that are phased (assigned to that parent), each mutation being phased independently with
probability `p`: given `X = n`, `Y ~ Bin(n, p)`, the law of the number of elements of a random
subset of `n` items that contains each item independently with probability `p`. It is the
composition `Po(λ) ⊗ₘ (n ↦ Bin(n, p))` of the Poisson law with the binomial kernel. Its image
under `(n, k) ↦ (k, n - k)`, the law of the phased and the unphased counts, is
`ProbabilityTheory.poissonBinomialSplit λ p`.

## Sources

- the phasing model of Gao et al. (2019), Materials and Methods, "Test for an Effect of Parental Age on the Male Mutation Bias".
