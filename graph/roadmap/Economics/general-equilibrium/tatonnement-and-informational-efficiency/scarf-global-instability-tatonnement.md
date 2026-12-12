# Scarf's Global Instability of Walrasian Tâtonnement

Existence and uniqueness of a competitive equilibrium do not imply that the Walrasian price-adjustment process converges to it. Scarf's three-good exchange economy has a unique equilibrium ray, yet every tâtonnement path that starts off the ray cycles around it forever. Together with the [Sonnenschein–Mantel–Debreu theorem](../uncertainty-and-incomplete-markets/sonnenschein-mantel-debreu/sonnenschein-mantel-debreu-theorem.md), which shows that aggregate excess demand is essentially unrestricted, this explains why global stability requires special assumptions.

## Statement

Consider three commodities and three consumers, with indices taken modulo $3$. Consumer $i \in \{1, 2, 3\}$ owns one unit of commodity $i$ and nothing else, and has the Leontief utility $u_i(x) = \min(x_i, x_{i+1})$. At prices $p \in \mathbb{R}^3_{++}$ consumer $i$ demands $p_i / (p_i + p_{i+1})$ units of each of commodities $i$ and $i+1$ and nothing of the third commodity, so the aggregate excess demand $Z \colon \mathbb{R}^3_{++} \to \mathbb{R}^3$ is

$$
Z_i(p) = \frac{p_i}{p_i + p_{i+1}} + \frac{p_{i-1}}{p_{i-1} + p_i} - 1, \qquad i = 1, 2, 3.
$$

Then:

1. $Z$ is smooth, homogeneous of degree zero, and satisfies Walras's law $p \cdot Z(p) = 0$;
2. $Z(p) = 0$ if and only if $p_1 = p_2 = p_3$, so the equilibrium price is unique up to scale;
3. for every initial price $p(0) \in \mathbb{R}^3_{++}$ with $p(0)$ not on the equilibrium ray, the tâtonnement

    $$
    \dot{p}(t) = Z\bigl(p(t)\bigr)
    $$

    has a unique solution defined for all $t \ge 0$, which stays in $\mathbb{R}^3_{++}$, keeps both $\lVert p(t) \rVert^2$ and $p_1(t)\, p_2(t)\, p_3(t)$ constant, and stays at a distance from the equilibrium ray bounded below by a positive constant. In particular, $p(t)$ does not converge to an equilibrium price.

**Proof sketch.** Consumer $i$ spends the income $p_i$ on equal amounts of commodities $i$ and $i+1$, which gives the demand. Walras's law follows because consumer $i$'s purchases cost $p_i \cdot \frac{p_i}{p_i + p_{i+1}} + p_{i+1} \cdot \frac{p_i}{p_i + p_{i+1}} = p_i$, the value of that consumer's endowment. A direct computation gives

$$
Z_i(p) = \frac{p_i\,(p_{i-1} - p_{i+1})}{(p_i + p_{i+1})(p_{i-1} + p_i)},
$$

so $Z(p) = 0$ forces $p_{i-1} = p_{i+1}$ for every $i$, that is $p_1 = p_2 = p_3$; conversely such prices clear all markets. Along a solution, $\frac{d}{dt} \lVert p \rVert^2 = 2\, p \cdot Z(p) = 0$ by Walras's law, and

$$
\frac{d}{dt} \log(p_1 p_2 p_3) = \sum_{i=1}^3 \frac{Z_i(p)}{p_i} = \frac{\sum_{i=1}^3 (p_{i-1} - p_{i+1})(p_{i-1} + p_{i+1})}{(p_1 + p_2)(p_2 + p_3)(p_3 + p_1)} = 0,
$$

because the numerator telescopes to $\sum_i (p_{i-1}^2 - p_{i+1}^2) = 0$. With $r = \lVert p(0) \rVert$ and $k = p_1(0) p_2(0) p_3(0) > 0$, the solution stays in the set $K = \{p : \lVert p \rVert = r,\ p_1 p_2 p_3 = k\}$, which is compact and contained in $\mathbb{R}^3_{++}$ because each coordinate is at least $k / r^2$; hence the solution exists for all time. On the sphere of radius $r$, the product $p_1 p_2 p_3$ attains its maximum $(r^2/3)^{3/2}$ only on the equilibrium ray, and $k$ is strictly smaller because $p(0)$ is off the ray. So $K$ is disjoint from the ray, and by compactness its distance from the ray is positive.

## Depends on

- [Exchange Economy](../first-welfare-theorem/exchange-economy.md)
- [Walras's Law for Excess Demand](../dot-product-excess-demand-eq-zero.md)

## Proof depends on

- [Walras's Law for Excess Demand](../dot-product-excess-demand-eq-zero.md)

## Sources

- Herbert Scarf, "Some Examples of Global Instability of the Competitive Equilibrium", *International Economic Review* 1(3):157–172, 1960, [doi:10.2307/2556215](https://doi.org/10.2307/2556215).
