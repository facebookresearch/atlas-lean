# Evolutionary fitness as a ranking order of strategies

Let $V$ be a topological space of strategies with a σ-algebra, and let $\mu_t$, for $t$ in a preordered set of times,
be measures on $V$, $\mu_t(A)$ being the presence of the set $A$ of strategies at time $t$. A function
$J : V \to \mathbb{R}$ is an **evolutionary fitness** if, for all strategies $v$ and $w$, $J(w) < J(v)$ implies that $v$
is better than $w$ in the [ranking order of strategies](strategy-better.md): some measurable neighbourhood of $v$ is
[strongly better](strongly-better.md) than some measurable neighbourhood of $w$.

## Remarks

The source's claims beyond the statement above. Kuzenkov and Morozov define: "In the case where there exists a functional J(v) which preserves the ranking order of strategies it is referred to as evolutionary fitness, i.e. from J(v)>J(w) it should follow that v≻w." (Definition 5, p. 4681), and state the variational principle: "among all elements v, only the strategies v∗ realising the global maximum of J(v) will survive in the population over time." (after Definition 5, p. 4681). The rest of the framework has pages of its own: [selection of a set of strategies](is-selected.md), the [ranking order of sets](better.md) and the [strong ranking order](strongly-better.md), their [transitivity](trans.md) and [strong transitivity](trans-2.md), that [the ranking order](is-strict-order-better.md) and [the strong ranking order](is-strict-order-strongly-better.md) are strict partial orders, that [a worse strategy loses a neighbourhood](exists-nhds-tendsto-zero.md), that [only global maximisers of an evolutionary fitness survive](exists-nhds-tendsto-zero-2.md), the [variational principle of selection](tendsto-measure-zero.md), and the [density-ratio criterion](strategy-better-of-density-ratio.md), with its form on a compact metric space of strategies in the [density criterion for the ranking of evolutionary strategies](better-strategy-of-uniform-density-ratio.md).

## Sources

- O. Kuzenkov, A. Morozov, *Towards the construction of a mathematically rigorous framework for the modelling of evolutionary fitness*, Bull. Math. Biol. 81 (2019), 4675–4700 (Definitions 2–5, pp. 4679–4681, and the remarks after Definition 5). <https://doi.org/10.1007/s11538-019-00602-3> (PMCID: PMC6874698)
