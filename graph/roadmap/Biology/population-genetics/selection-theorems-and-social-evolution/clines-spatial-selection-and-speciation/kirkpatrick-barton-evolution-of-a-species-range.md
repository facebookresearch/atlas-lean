# Kirkpatrick–Barton theory of range limits from gene flow

Along an environmental gradient, gene flow from the centre of a species' range can swamp adaptation at the periphery; in a coupled density–trait model with viable demography, Kirkpatrick and Barton found that a steep enough gradient stops range expansion.

Let population density $n(x,t) > 0$ and mean trait $\bar z(x,t)$ on $\mathbb{R}$ satisfy $\partial_tn = \frac{\sigma^2}{2}\partial_x^2n + n\big(r(1 - n/K) - \frac{(\bar z - bx)^2 + G}{2V_s}\big)$ and $\partial_t\bar z = \frac{\sigma^2}{2}\partial_x^2\bar z + \sigma^2\partial_x\log n\,\partial_x\bar z - G\frac{\bar z - bx}{V_s}$, with $r, K, \sigma^2, G, V_s > 0$ constant and gradient $b \ge 0$. Assume the demography is viable at the local optimum, $r > G/(2V_s)$, and start from a localized population adapted at its centre.

**Theorem (Kirkpatrick and Barton, 1997).** Under the hypotheses above, in the regime of the authors' analytical approximation and numerical solutions, the outcome depends on the gradient: for shallow gradients the population expands as a travelling wave with $\bar z \approx bx$, and above a critical gradient $b^{*}$ it settles to a stationary range of finite width,

$$
b < b^{*} \implies \text{expansion}, \qquad b > b^{*} \implies \text{limited range},
$$

where $b^{*}$ depends on $r$, $\sigma^2$, $G$ and $V_s$ as given by the authors. Without the viability condition the population declines everywhere (per-capita growth is negative even at the optimum), so no expansion occurs for any $b$. The limit arises because asymmetric gene flow from the abundant centre keeps peripheral trait means away from the local optimum.

## Depends on

- [A strictly decreasing front exists at the minimal speed](../../../pattern-formation/fisher-kpp-travelling-waves/exists-is-front-two-mul-sqrt.md)
- [Lande's equation for multivariate traits](../../../quantitative-genetics/lande-s-selection-gradient/selection-differential-mv-eq.md)

## Proof depends on

- [A strictly decreasing front exists at the minimal speed](../../../pattern-formation/fisher-kpp-travelling-waves/exists-is-front-two-mul-sqrt.md)
- [Lande's equation for multivariate traits](../../../quantitative-genetics/lande-s-selection-gradient/selection-differential-mv-eq.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Coupled reaction–diffusion equations for density and mean trait.
2. Viability condition and travelling or stationary states.
3. Critical gradient from the authors' approximation and numerics.

## Sources

- [M. Kirkpatrick and N. H. Barton, *Evolution of a species' range*, Amer. Natur. 150 (1997), 1–23](https://doi.org/10.1086/286054)
