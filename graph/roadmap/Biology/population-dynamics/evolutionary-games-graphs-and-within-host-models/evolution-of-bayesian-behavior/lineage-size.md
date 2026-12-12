# Lineage size in the binary choice model

For real numbers `n₀`, `c t`, `xa t` and `xb t`
(`t = 0, 1, …`), the lineage size after `T` generations is
`n₀ * ∏_{t < T} (c t * xa t + (1 - c t) * xb t)`.

When `n₀` is the initial number of individuals, `c t ∈ [0, 1]` is the probability that an
individual of generation `t` takes action `a`, and `xa t` and `xb t` are the offspring numbers of
the actions `a` and `b` in that generation, shared by all its individuals, this is the
large-population form of the lineage size: the fraction of the individuals of generation `t` that
take action `a` is taken to be `c t`. The source obtains the product from the law of large numbers
over the individuals of each generation; here it is the definition.

## Sources

- A. W. Lo and R. Zhang, "The evolutionary origin of Bayesian heuristics and finite memory", iScience 24(8) (2021), 102853, STAR Methods, equations (7) and (10).
