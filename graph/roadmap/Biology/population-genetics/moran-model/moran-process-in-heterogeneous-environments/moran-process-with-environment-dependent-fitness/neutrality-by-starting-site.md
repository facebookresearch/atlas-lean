# Neutrality as equality of fixation sums over starting sites

Let $E$ be a [Moran environment](environment.md) with $N \ge 1$ sites partitioned into $m$ nonempty environments. The rates in environment $i$ are positive real numbers $a_i$ for mutants (type $A$) and $b_i$ for residents (type $B$).

Write $V$ for the sites, $P_E$ for the [transition matrix](transition.md) on sets of mutant sites and $F_E(S)$ for the [mutant fixation probability](../../fixation-prob-from.md) starting from $S$. The mutant type is [neutral](neutrality.md) relative to the resident type if and only if

$$\sum_{v\in V} F_E(\{v\}) = \sum_{v\in V}\lim_{n\to\infty} P_E^n(V\setminus\{v\},\varnothing).$$

In other words, neutrality means that a single mutant among residents and a single resident among mutants have the same chance of taking over when their starting sites are chosen uniformly.

## Sources

- K. Kaveh, A. McAvoy, M. A. Nowak, "Environmental fitness heterogeneity in the Moran process", Royal Society Open Science (2019), <https://doi.org/10.1098/rsos.181661> (PMC6366185).
