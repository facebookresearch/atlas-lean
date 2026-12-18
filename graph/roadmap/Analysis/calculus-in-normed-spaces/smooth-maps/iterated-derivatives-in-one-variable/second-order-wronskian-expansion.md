# Second-order expansion of an augmented Wronskian

Let $I\subseteq\mathbb R$ be an open interval, let $q_0,q_1$ be [continuous](../../../../Topology/topological-spaces/continuous-map.md) real functions on $I$, let $u,v\in$ [$C^2(I;\mathbb R)$](../continuous-differentiability-on-a-set.md) be [linearly independent](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md) solutions of $y''+q_1y'+q_0y=0$ on $I$, and let $x\in C^2(I;\mathbb R)$. For every $t\in I$, their [Wronskians](wronskian.md) and [derivatives](../../frechet-derivatives/derivative-at-a-point.md) satisfy

$$
W(u,v,x)(t)=W(u,v)(t)x''(t)-(W(u,v))'(t)x'(t)+W(u',v')(t)x(t).
$$

## Depends on

- [Continuous differentiability on a set](../continuous-differentiability-on-a-set.md)
- [Wronskian](wronskian.md)
- [Fréchet derivative at a point](../../frechet-derivatives/derivative-at-a-point.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- The expansion of a $3\times3$ determinant along a row by its cofactors (not yet a graph page)
- [Derivative of a product of functions with values in a normed algebra](../../frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)

## Expansion

A good expansion proves the identity by expanding the $3\times3$ determinant $W(u,v,x)$ along its entries $x$, $x'$ and $x''$ and identifying the cofactor of $x'$, up to sign, with the derivative of $W(u,v)$, computed by the [product rule](../../frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md), each step from a source that states it.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=99), AMS Graduate Studies in Mathematics 140, §3.5, p. 88, (3.112).
- Author's preliminary version of Teschl (2012), `ode.pdf`, SHA-256 362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e, read; the locators follow its printed pages.
