# Uniform pathwise Riemann-sum approximation

Let $f$ be [holomorphic](../../cauchy-riemann-equations/holomorphic-function.md) on an open set $U\subseteq\mathbb C$, let $K\subset U$ be [compact](../../../../../Topology/compactness/compact-subsets/compact-subset.md), and let $\gamma:[0,1]\to U$ be a piecewise-$C^1$ path that never meets $K$. Given $\varepsilon>0$, some partition $0=t_0<t_1<\cdots<t_k=1$ makes the Riemann sum

$$S(z)=\sum_{j=1}^k\frac{f(\gamma(t_j))}{\gamma(t_j)-z}\bigl(\gamma(t_j)-\gamma(t_{j-1})\bigr)$$

approximate the Cauchy integral uniformly on $K$:

$$\left|\int_\gamma\frac{f(\zeta)}{\zeta-z}\,d\zeta-S(z)\right|\le\varepsilon\quad\text{for every }z\in K.$$

## Depends on

- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Holomorphic function](../../cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

Write $F(z,t)=\frac{f(\gamma(t))}{\gamma(t)-z}$ for $z\in K$ and $t\in[0,1]$.

- Prove that there is $\delta>0$ with $|F(z,t)\gamma'(t)-F(z,\tau)\gamma'(t)|<\varepsilon$ for all $z\in K$ and all $t,\tau\in[0,1]$ with $|t-\tau|<\delta$ (Lebl, 2026, §9.2, proof of Lemma 9.2.1, p. 210).
- Prove that if $t_j-t_{j-1}<\delta$, then $\left|\int_{t_{j-1}}^{t_j}F(z,t)\gamma'(t)\,dt-F(z,t_j)\bigl(\gamma(t_j)-\gamma(t_{j-1})\bigr)\right|\le\varepsilon(t_j-t_{j-1})$ for every $z\in K$, writing $\gamma(t_j)-\gamma(t_{j-1})=\int_{t_{j-1}}^{t_j}\gamma'(t)\,dt$ by the [integral of a derivative](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md) on each $C^1$ piece of $\gamma$ in $[t_{j-1},t_j]$ (Lebl, 2026, §9.2, proof of Lemma 9.2.1, p. 210).

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=209), version 1.10 (November 5, 2026), §9.2, proof of Lemma 9.2.1, pp. 209–210.
- Version read: J. Lebl, *Guide to Cultivating Complex Analysis*, version 1.10 (November 5, 2026), PDF SHA-256 e36ed0826abe88402553dcd96230899a6b6477988e29754878d10efbe818a1b1.
