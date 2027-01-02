# Fixation from one mutant in a given environment

Let $E$ be a [Moran environment](environment.md) with $N \ge 1$ sites partitioned into $m$ nonempty environments. The rates in environment $i$ are positive real numbers $a_i$ for mutants (type $A$) and $b_i$ for residents (type $B$).

Choose one representative site $v_i$ in each environment $i$. Write $F_E(S)$ for the [fixation probability](../../fixation-prob-from.md) from a set $S$ of mutant sites. For each $i$, the probability that mutants take over when only $v_i$ initially holds a mutant is

$$\rho_{e_i,A}(E) = F_E(\{v_i\}).$$

The [choice of site within the environment](../../fixation-prob-from-singleton.md) does not affect this value.

## Sources

- K. Kaveh, A. McAvoy, M. A. Nowak, "Environmental fitness heterogeneity in the Moran process", Royal Society Open Science (2019), <https://doi.org/10.1098/rsos.181661> (PMC6366185).
