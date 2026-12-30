# Consumer growth through shared limiting factors

Let $n \ge 1$ be the number of consumer species and $k \ge 0$ the number of
limiting factors. Write $x_i \ge 0$ for the density of species $i$ and
$R \in \mathbb{R}^k$ for the factor levels. Each per capita growth rate
$g_i$ is a real-valued function of $R$ alone. The consumer component of the
vector field is the map

$$
(x,R) \longmapsto \bigl(x_i g_i(R)\bigr)_{i=1}^n.
$$

Thus $\dot x_i(t) = x_i(t)g_i(R(t))$ along a trajectory. This component
specifies no evolution law for $R$. In the affine case write
$g_i(R) = b_i \cdot R - m_i$, where $b_i$ is row $i$ of a real $n \times k$
matrix $B$ and $m \in \mathbb{R}^n$. We allow $k=0$ by convention, with
empty dot product zero.

## Sources

The consumer component is common to equations (4) and (7) in Section 1,
pp. 153–154. The affine notation uses the sign convention of equation (1), p. 152.

- R. A. Armstrong and R. McGehee, Competitive exclusion, Am. Nat. 115 (1980), 151–170, Introduction and Sections 1 and 2. <https://doi.org/10.1086/283553>
