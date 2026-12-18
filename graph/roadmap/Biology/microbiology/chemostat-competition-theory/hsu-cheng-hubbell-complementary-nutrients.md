# Hsu-Cheng-Hubbell global analysis of competition for two complementary nutrients

For two microbial species competing for two essential nutrients with crossed break-even concentrations, a coexistence equilibrium exists exactly when the supply point lies in the open cone of consumption vectors at the crossing point.

Let $S_j' = D(S_j^0 - S_j) - \sum_{i=1}^2\frac{x_i}{y_{ij}}\min\bigl(\mu_{i1}(S_1), \mu_{i2}(S_2)\bigr)$ for nutrients $j = 1, 2$, and $x_i' = x_i\bigl(\min(\mu_{i1}(S_1), \mu_{i2}(S_2)) - D\bigr)$, with $D, S_j^0, y_{ij} > 0$ and Monod functions $\mu_{ij}(S) = m_{ij}S/(a_{ij} + S)$, $m_{ij} > D$. Let $R_{ij}$ be the break-even concentration, $\mu_{ij}(R_{ij}) = D$, and assume crossed break-even pairs $R_{11} < R_{21}$ and $R_{22} < R_{12}$. Put $R^* = (R_{21}, R_{12})$ and consumption vectors $q_i = (1/y_{i1}, 1/y_{i2})$, assumed non-parallel.

**Theorem (Hsu, Cheng and Hubbell, 1981).** At any equilibrium with $x_1, x_2 > 0$, species $1$ is limited by nutrient $2$ and species $2$ by nutrient $1$, so $(S_1, S_2) = R^*$ and $S^0 - R^* = x_1q_1 + x_2q_2$. Hence a coexistence equilibrium exists, and is then unique, if and only if

$$
S^0 - R^* \in \{\,t_1q_1 + t_2q_2 : t_1, t_2 > 0\,\}.
$$

Supply points outside this open cone (for instance below the break-even concentrations) admit no coexistence equilibrium. When the cone condition holds, the coexistence equilibrium is locally asymptotically stable if each species consumes relatively more of the nutrient limiting it, $y_{11}/y_{12} > y_{21}/y_{22}$, and is a saddle (bistability) under the reverse strict inequality; Hsu, Cheng and Hubbell show that in the first case it attracts every solution with both species present.

## Depends on

None.

## Proof depends on

- [Tilman resource-ratio coexistence and stability criterion](../../../Biology/microbiology/multi-resource-chemostats/tilman-resource-ratio-coexistence-criterion.md)
- [LaSalle's invariance principle](../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Chemostat with two essential resources, the minimum law and the crossed break-even pairs.
2. Equilibrium conditions: limitation pattern at coexistence and the supply-cone criterion.
3. Local stability by the consumption ordering and the global convergence result of the source.

## Sources

- [S. B. Hsu, K. S. Cheng and S. P. Hubbell, *Exploitative competition of microorganisms for two complementary nutrients in continuous cultures*, SIAM J. Appl. Math. 41 (1981), 422-444](https://doi.org/10.1137/0141036)
