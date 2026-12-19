# N-strain SIS model with co-colonization

Take $N \ge 1$ strains. Hosts are susceptible ($S$), singly colonized by strain $i$ ($I_i$), or co-colonized by strain $i$ and then strain $j$ ($I_{ij}$, including $I_{ii}$), as proportions of a constant population. The transmission rate is $\beta \ge 0$, the clearance rate $\gamma \ge 0$ and the birth and death rate $d \ge 0$, with $\gamma + d > 0$, and the co-colonization factors are $K_{ij} > 0$. A solution consists of real functions $S$, $I_i$ and $I_{ij}$ of time that are differentiable at every $t \ge 0$ (with two-sided derivatives, also at $t = 0$) and satisfy there

$$\begin{aligned} \dot S &= d - S\sum_{j} F_j - dS + \gamma(1 - S), \\ \dot I_i &= F_i S - I_i \sum_j K_{ij} F_j - (d + \gamma) I_i, \\ \dot I_{ij} &= I_i K_{ij} F_j - (d + \gamma) I_{ij}, \end{aligned} \qquad F_i = \beta\Bigl(I_i + \frac12\sum_{j}(I_{ij} + I_{ji})\Bigr),$$

with $S$, every $I_i$ and every $I_{ij}$ nonnegative for $t \ge 0$, and $S(0) + \sum_i I_i(0) + \sum_{i,j} I_{ij}(0) = 1$.

Let $D_i = \frac12\sum_j (I_{ij} + I_{ji})$ (the strain-$i$ share of co-colonization), $J_i = I_i + D_i$ (hosts transmitting strain $i$), $I = \sum_i I_i$, $D = \sum_{i,j} I_{ij} = \sum_i D_i$, $T = I + D = \sum_i J_i$, $m = \gamma + d$ and $R_0 = \beta/m$.

The model's aggregate dynamics and neutral case are stated on their own pages: the [aggregate equations](../../has-deriv-at-aggregate.md), the [endemic state](../../endemic-equilibrium.md) and its [uniqueness](../../endemic-equilibrium-iff.md), the [co-colonization at equilibrium](../../double-eq-of-stationary.md), the [relaxation of the total singles](../../neutral-single-total.md), the [conserved and decaying modes](../../neutral-modes.md) and the [limiting strain frequencies](../../neutral-tendsto-frequencies.md).

## Sources

- S. Madec and E. Gjini, *Predicting N-strain coexistence from co-colonization interactions: epidemiology meets ecology and the replicator equation*, Bull. Math. Biol. (2020), <https://doi.org/10.1007/s11538-020-00816-w>, PMCID PMC7595998 (Section 2, model (1); Section 3.1, equations (2)–(9)).
