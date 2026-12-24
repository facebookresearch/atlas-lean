# Competitive exclusion on periodic orbits with affine growth

Let $n > k \ge 0$ be integers, $B \in \mathbb{R}^{n \times k}$ and
$m \in \mathbb{R}^n$. Suppose the consumer densities $x : \mathbb{R} \to (0,\infty)^n$
and the limiting factors $R : \mathbb{R} \to \mathbb{R}^k$ have
a common period $T > 0$. Assume $R$ is continuous, $x$ is differentiable and
$\dot x_i(t) = x_i(t)((BR(t))_i - m_i)$ for every $t$ and $i=1,\ldots,n$.
Then the mean factor levels over a period satisfy

$$
B\overline R = m, \qquad \overline R = \frac{1}{T}\int_0^T R(t)\,dt.
$$

Outside a closed set of Lebesgue measure zero in the joint parameter space of
$(B,m)$, no such positive periodic solution exists for any $T > 0$.

## Depends on

- [Consumer growth through shared limiting factors](limiting-factors-and-consumer-growth.md)

## Proof depends on

- [Generic competitive exclusion at fixed densities](competitive-exclusion-at-fixed-densities.md)

## Expansion

Separate the zero mean of each surviving consumer's per capita growth rate over
a period from the exclusion statement for affine growth.

## Sources

Armstrong and McGehee give the one-resource balance for a consumer returning
to its initial density in Appendix B, p. 166. The version for $k$ factors
and its generic exclusion conclusion are derived here.

- R. A. Armstrong and R. McGehee, Competitive exclusion, Am. Nat. 115 (1980), 151–170, Introduction and Sections 1 and 2. <https://doi.org/10.1086/283553>
