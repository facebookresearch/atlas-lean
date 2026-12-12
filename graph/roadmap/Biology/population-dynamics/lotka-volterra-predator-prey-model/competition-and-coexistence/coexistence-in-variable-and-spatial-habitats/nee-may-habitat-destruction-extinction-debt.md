# Nee-May and Tilman-May-Lehman-Nowak habitat destruction and extinction debt

In patch-occupancy models with a competitive hierarchy, destroying a fraction D of habitat harms the superior competitor and can increase the abundance of an inferior competitor that colonizes better.

Let $p_i \ge 0$ be the fractions of patches occupied by species $i$ (ranked from best to worst competitor), with colonization rates $c_i > 0$, extinction rates $m_i > 0$ and a fraction $D \in [0, 1)$ of patches destroyed, and $\dot p_i = c_ip_i\bigl(1 - D - \sum_{j \le i}p_j\bigr) - m_ip_i - \sum_{j < i}c_jp_jp_i$.

**Theorem (Nee and May, 1992; Tilman, May, Lehman and Nowak, 1994).** The equilibrium occupancies are given recursively, as long as the earlier ones are positive, by

$$
p_1^* = 1 - D - \frac{m_1}{c_1}, \qquad p_i^* = 1 - D - \frac{m_i}{c_i} - \sum_{j < i}p_j^*\Bigl(1 + \frac{c_j}{c_i}\Bigr).
$$

A single species persists iff $D < 1 - m_1/c_1$. For two species coexisting at $D = 0$, $\partial p_1^*/\partial D = -1$ and $\partial p_2^*/\partial D = c_1/c_2 > 0$ while $p_1^* > 0$; so the superior competitor goes extinct first, at $D_1 = 1 - m_1/c_1$, and the inferior one persists until $D_2 = 1 - m_2/c_2 > D_1$. Species whose equilibrium occupancy becomes nonpositive decline slowly to extinction after the destruction (extinction debt). With three or more species the order of extinctions depends on the parameters and need not start with the best competitor.

## Depends on

None.

## Proof depends on

- [Levins metapopulation model as a logistic equation](../../../../../Biology/population-dynamics/levins-metapopulation-model/levins-eq-logistic.md)
- [LaSalle's invariance principle](../../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Levins patch model with habitat destruction and the single-species threshold.
2. Hierarchical multispecies patch model and the recursive equilibrium occupancies with destruction.
3. The two-species extinction order, the extinction debt, and the parameter dependence for more species.

## Sources

- [S. Nee and R. M. May, *Dynamics of metapopulations: habitat destruction and competitive coexistence*, J. Anim. Ecol. 61 (1992), 37-40](https://doi.org/10.2307/5506)
- [D. Tilman, R. M. May, C. L. Lehman and M. A. Nowak, *Habitat destruction and the extinction debt*, Nature 371 (1994), 65-66](https://doi.org/10.1038/371065a0)
