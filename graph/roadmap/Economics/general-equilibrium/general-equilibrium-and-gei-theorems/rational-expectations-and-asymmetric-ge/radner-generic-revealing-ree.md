# Radner generic existence of revealing REE

When pooled private information takes finitely many values, Radner showed that for generic exchange economies some rational expectations equilibrium has prices revealing all pooled information, so every trader acts as if fully informed.

**Setting.** There are $L\ge 2$ commodities and traders $i=1,\dots,m$. The pooled information $s=(s_1,\dots,s_m)$ takes values in a finite set $T$, each value with positive probability. Trader $i$ has endowment $e_i\in\mathbb{R}^L_{++}$; for $t\in T$ the full-communication economy $\mathcal{E}_t$ gives trader $i$ the utility $v_i(x,t)=\mathbb{E}[u_i(x,\cdot)\mid s=t]$ on $\mathbb{R}^L_{++}$, smooth, strictly increasing, differentiably strictly concave, with indifference surfaces not meeting the boundary of the orthant. Prices lie in the open simplex $\Delta^\circ$ of dimension $L-1\ge 1$. Economies are parametrized by endowments and utility profiles as in the source, and generic means for all parameters in an open dense subset.

**Theorem (Radner 1979).** For a generic economy there are Walrasian equilibrium prices $p^*(t)$ of $\mathcal{E}_t$, one for each $t\in T$, such that

$$
t\ne t'\implies p^*(t)\ne p^*(t').
$$

Consequently $\phi=p^*$ is a fully revealing rational expectations price function: $\sigma(s_i,\phi(s))=\sigma(s)$ for every trader $i$, and the full-communication demands at $p^*(s)$ are optimal and clear all markets.

**Boundary cases.** For $L=1$ there are no relative prices and nothing can be revealed; for $|T|=1$ the statement reduces to existence of Walrasian equilibrium.

## Expansion

- Generic economies are regular: each $\mathcal{E}_t$ has finitely many equilibria, each locally a smooth function of the parameters.
- Perturbing utilities only at the value $t$ moves the equilibrium prices of $\mathcal{E}_t$ with a derivative of full rank $L-1$, independently of the other values.
- A coincidence $p^*(t)=p^*(t')$ has codimension $L-1\ge 1$; with finitely many pairs, transversality shows it is avoided on an open dense set.
- When the price reveals $s$, conditioning on $(s_i,P)$ equals conditioning on $s$, so full-communication demands are optimal and clear markets.

## Depends on

- [Noisy rational expectations price function](noisy-ree-price-function.md)

## Proof depends on

None.

## Sources

- Radner, R. (1979). [Rational expectations equilibrium: generic existence and the information revealed by prices, *Econometrica* 47, 655-678](https://doi.org/10.2307/1910413).
