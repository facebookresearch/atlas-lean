# Directional technology distance function

The directional technology distance function measures the largest simultaneous contraction of inputs and expansion of outputs along a chosen direction that keeps a plan feasible. It generalizes Shephard's radial distance functions. For closed convex technologies with free disposal it is the additive dual of profit, under the price normalization and finiteness conditions of the [directional distance duality theorem](ccf-directional-distance-profit.md).

**Setting.** Let $T\subseteq\mathbb{R}^n_+\times\mathbb{R}^m_+$ be a nonempty closed technology of feasible input-output pairs $(x,y)$, and fix a direction $g=(g_x,g_y)\in\mathbb{R}^n_+\times\mathbb{R}^m_+$ with $g\neq 0$.

**Definition (directional technology distance function).** For $(x,y)\in\mathbb{R}^n_+\times\mathbb{R}^m_+$,

$$
\vec D_T(x,y;g_x,g_y)=\sup\{\beta\in\mathbb{R}:(x-\beta g_x,\,y+\beta g_y)\in T\},
$$

with the convention $\sup\emptyset=-\infty$.

**Conventions.**

- If $T$ satisfies free disposal of inputs and outputs, then $(x,y)\in T$ iff $\vec D_T(x,y;g)\ge 0$.
- Translation property: $\vec D_T(x-\alpha g_x,y+\alpha g_y;g)=\vec D_T(x,y;g)-\alpha$ whenever $\alpha\in\mathbb R$ and the translated pair is in the nonnegative orthant.
- With $g=(0,y)$ and $y\neq0$, one has $\vec D_T(x,y;0,y)=1/D_o(x,y)-1$ whenever $0<D_o(x,y)<+\infty$, linking it to the [Shephard input and output distance functions](shephard-distance-functions.md).

## Depends on

- [Shephard input and output distance functions](shephard-distance-functions.md)

## Proof depends on

None.

## Sources

- Chambers, Chung and Fare (1998), Profit, directional distance functions, and Nerlovian efficiency, Journal of Optimization Theory and Applications 98(2), 351-364: [doi:10.1023/a:1022637501082](https://doi.org/10.1023/a:1022637501082)
- Luenberger (1992), Benefit functions and duality, Journal of Mathematical Economics 21(5), 461-481: [doi:10.1016/0304-4068(92)90035-6](https://doi.org/10.1016/0304-4068(92)90035-6)
