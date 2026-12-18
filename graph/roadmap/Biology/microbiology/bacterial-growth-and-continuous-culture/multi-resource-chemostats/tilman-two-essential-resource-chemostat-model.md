# Tilman two-essential-resource chemostat model

In the León–Tumpson–Tilman two-resource chemostat, two microbial species compete for two perfectly essential Liebig-limited nutrients with fixed stoichiometric consumption vectors $c_i = (c_{i1}, c_{i2})$ and single-resource break-even requirements $R_{ij}^*$, creating the geometry of zero-net-growth isoclines.

**Definition.** Fix dilution rate $D > 0$, positive supply concentrations $(S_1, S_2) \in \mathbb{R}_{>0}^2$, positive stoichiometric consumption entries $c_{ij} > 0$ ($i, j \in \{1, 2\}$), and four $C^1$ strictly increasing growth functions $\mu_{ij} \colon [0, \infty) \to [0, \infty)$ satisfying $\mu_{ij}(0) = 0$ and $\lim_{R \to \infty} \mu_{ij}(R) > D$.

1. **Liebig minimum-law growth rate:** For species $i \in \{1, 2\}$ at resource levels $(R_1, R_2) \in [0, \infty)^2$,

$$g_i(R_1, R_2) = \min\bigl(\mu_{i1}(R_1),\, \mu_{i2}(R_2)\bigr).$$

2. **Break-even requirements ($R^*$ values):** For each $i, j \in \{1, 2\}$, let $R_{ij}^* > 0$ be the unique solution of $\mu_{ij}(R_{ij}^*) = D$. The zero-net-growth isocline (ZNGI) of species $i$ is the L-shaped boundary

$$\bigl\{(R_1, R_2) \in \mathbb{R}_{\ge 0}^2 : R_1 \ge R_{i1}^*,\ R_2 \ge R_{i2}^*,\ \min(R_1 - R_{i1}^*,\, R_2 - R_{i2}^*) = 0\bigr\}.$$

3. **Chemostat ODE system:** For biomasses $N_1, N_2 \ge 0$ and resources $R_1, R_2 \ge 0$,

$$\dot{N}_i = \bigl(g_i(R_1, R_2) - D\bigr)\, N_i, \qquad \dot{R}_j = D(S_j - R_j) - \sum_{i=1}^2 c_{ij}\, g_i(R_1, R_2)\, N_i.$$

The two linear conservation combinations $Z_j = R_j + c_{1j} N_1 + c_{2j} N_2$ ($j = 1, 2$) satisfy $\dot{Z}_j = D(S_j - Z_j)$ and relax exponentially to $S_j$.

## Depends on

- [Monod growth kinetics and batch-culture yield model](../microbial-growth/monod-growth-and-yield-model.md)
- [Competitive exclusion in the chemostat](../../../population-dynamics/species-interactions-and-chemostats/chemostat/competitive-exclusion-in-the-chemostat.md)

## Proof depends on

None.

## Sources

- J. A. León and D. B. Tumpson, "Competition between two species for two complementary or substitutable resources", *Journal of Theoretical Biology* 50(1) (1975), 185–201, Sec. 2. <https://doi.org/10.1016/0022-5193(75)90032-6>
- D. Tilman, "Resources: A Graphical-Mechanistic Approach to Competition and Predation", *The American Naturalist* 116(3) (1980), 362–393, Sec. "Essential Resources". <https://doi.org/10.1086/283633>
