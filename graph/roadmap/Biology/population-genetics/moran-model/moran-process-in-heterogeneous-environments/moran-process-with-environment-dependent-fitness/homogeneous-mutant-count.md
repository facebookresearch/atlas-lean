# Mutant counts follow the classical Moran process at homogeneous rates

Let $E$ be a [Moran environment](environment.md) with $N \ge 1$ sites partitioned into $m$ nonempty environments. Suppose that in every environment $i$ the positive real rates $a_i$ and $b_i$ equal their respective means over sites: $a_i = \bar a$ for [mutants](mean-mutant-rate.md) (type $A$) and $b_i = \bar b$ for [residents](mean-resident-rate.md) (type $B$).

Let $P_E$ be the [transition matrix](transition.md) on sets of mutant sites. Write $Q_r$ for the [classical Moran transition matrix](../../moran-prob.md) on counts in a population of size $N$ with mutant relative fitness $r=\bar a/\bar b$. For every initial set $S$ of mutant sites and every integer $0\le j\le N$, the probability of having $j$ mutants after one step is

$$\sum_{T:\,|T|=j} P_E(S,T) = Q_r(|S|,j).$$

## Sources

- K. Kaveh, A. McAvoy, M. A. Nowak, "Environmental fitness heterogeneity in the Moran process", Royal Society Open Science (2019), <https://doi.org/10.1098/rsos.181661> (PMC6366185).
