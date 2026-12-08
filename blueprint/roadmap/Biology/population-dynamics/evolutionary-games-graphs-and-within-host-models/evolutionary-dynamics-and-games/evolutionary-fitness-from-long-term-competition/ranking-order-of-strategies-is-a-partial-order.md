# Ranking order of strategies is a partial order

This page defines when one inherited strategy counts as fitter than another in a self-reproducing population with clonal inheritance. It compares how the abundances of the two strategies behave over long times, and it says what kind of relation this gives on the space of strategies.

**Setting.** Inherited strategies $v$ range over a compact subset of a metric space $V$ with a Borel measure. The abundance $\rho(v,t) \ge 0$ of strategy $v$ at time $t$ (for example its population size, biomass or density) is a continuous function of $v$ and $t$, and $\rho(v,t) = 0$ when $v$ is absent. The total population is uniformly bounded, and inheritance is clonal ($\rho(v, t_0) = 0$ implies $\rho(v,t) = 0$ for $t > t_0$). A neighbourhood of $v$ is an open subset of $V$ that contains $v$.

**Definition.** Strategy $v$ is fitter than $w$, written $v \succ w$, if $\rho(w', t)/\rho(v', t) \to 0$ as $t \to \infty$ uniformly for $v'$, $w'$ in neighbourhoods of $v$, $w$. This relation is transitive and anti-reflexive, hence a partial order.

## Sources

- S. K. Sandhu, A. Morozov, O. Kuzenkov, "Revealing evolutionarily optimal strategies in self-reproducing systems via a new computational approach", Bulletin of Mathematical Biology 81 (2019) 4701–4725, Sect. 2.1: Definition 1, eq. (2) and the remark after it, <https://doi.org/10.1007/s11538-019-00663-4>, PMCID: PMC6874526.
