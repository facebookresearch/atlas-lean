# Factorial difference bound for iterates of a Picard operator

Let $d\ge1$ be an integer, let $x_0\in\mathbb R^d$, and let $T_0,\delta>0$. Write $J=[0,T_0]$, use the Euclidean norm on $\mathbb R^d$, and set $B=\{u\in\mathbb R^d:\|u-x_0\|\le\delta\}$. Let $f:J\times B\to\mathbb R^d$ be continuous and suppose that $\int_0^{T_0}\max_{u\in B}\|f(s,u)\|\,ds\le\delta$. Assume that $f(s,\cdot)$ is Lipschitz on $B$ for each $s\in J$, so that $L:J\to[0,\infty)$ defined by

$$L(s)=\sup_{\substack{u,v\in B\\u\ne v}}\frac{\|f(s,u)-f(s,v)\|}{\|u-v\|}$$

is finite-valued. Assume that $L$ is Lebesgue measurable and integrable on $J$, and let $A(t)=\int_0^t L(s)\,ds$ denote its Lebesgue integral over $[0,t]$ for $t\in J$. On the continuous curves $z:J\to B$, the Picard operator $P$ is the self-map given by $(Pz)(t)=x_0+\int_0^t f(s,z(s))\,ds$. For any two such curves $z,w$, every integer $m\ge1$, and every $t\in J$, its $m$-fold composition $P^m$ satisfies

$$\|(P^m z)(t)-(P^m w)(t)\|\le\frac{A(t)^m}{m!}\max_{0\le r\le t}\|z(r)-w(r)\|.$$

## Depends on

- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)

## Sources

- Gerald Teschl, Ordinary Differential Equations and Dynamical Systems, American Mathematical Society, Graduate Studies in Mathematics 140 (2012), author-hosted preliminary version, §2.3, proof of Theorem 2.5, (2.23)–(2.26) and (2.29), pp. 40–41.
