# Geometric intermutation distances in the Bernoulli model

If the bases `0, 1, 2, …` are
mutated independently with probability `q ≠ 0`, each intermutation distance
`d j = mutationSite X (j + 1) - mutationSite X j` has the geometric law on `{1, 2, …}`: the image
of `geometricMeasure q` (the law of the number of failures before the first success) under
`n ↦ n + 1`, so that `P(d j = x) = (1 - q)^(x - 1) q` for `x ≥ 1`
(`IsBernoulliSiteModel.measureReal_intermutationDistance_eq`).

## Sources

- W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed., Wiley (1968), §VI.8.
