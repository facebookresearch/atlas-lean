# Uniform pathwise Riemann-sum approximation

Let $U\subseteq\mathbb C$ be open, $K\subset U$ [compact](../../../../../Topology/compactness/compact-subsets/compact-subset.md), $f:U\to\mathbb C$ [holomorphic](../../cauchy-riemann-equations/holomorphic-function.md), and $\gamma:[0,1]\to U$ a piecewise-$C^1$ path with $\gamma(t)\notin K$ for all $t$. Then for every $\varepsilon>0$ there are $0=t_0<t_1<\cdots<t_k=1$ such that, with

$$S(z)=\sum_{j=1}^k\frac{f(\gamma(t_j))}{\gamma(t_j)-z}\bigl(\gamma(t_j)-\gamma(t_{j-1})\bigr),$$

we have

$$\left|\int_\gamma\frac{f(\zeta)}{\zeta-z}\,d\zeta-S(z)\right|\le\varepsilon\quad\text{for all }z\in K.$$

## Depends on

- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Holomorphic function](../../cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- Uniform continuity on the compact set $K\times[0,1]$ (proof of Lemma 9.2.1, p. 209).
- Boundedness of $\gamma'$ (proof of Lemma 9.2.1, p. 209).
- Choice of $\delta$ with pointwise bound $<\varepsilon$ and a partition of mesh $<\delta$ (proof of Lemma 9.2.1, pp. 209–210).
- The fundamental-theorem-of-calculus estimate on each subinterval, with the triangle inequality (proof of Lemma 9.2.1, p. 210).

## Expansion

Prove the uniform continuity of $(z,t)\mapsto f(\gamma(t))/(\gamma(t)-z)$ on $K\times[0,1]$, the boundedness of $\gamma'$, and the fundamental-theorem-of-calculus step (proof of Lemma 9.2.1, pp. 209–210).

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=209), version 1.10 (November 5, 2026), §9.2, proof of Lemma 9.2.1, pp. 209–210.
