# Derivatives of a solution along its jet

Let $U\subseteq\mathbb C\times\mathbb C$ be open, let $f:U\to\mathbb C$ be complex differentiable on $U$ as a function of two variables, and let $F_j$ be its [jet functions](jet-functions-of-a-scalar-analytic-equation.md). Let $D$ be an open disc and let $w:D\to\mathbb C$ be holomorphic with $(z,w(z))\in U$ and $w'(z)=f(z,w(z))$ for every $z\in D$. Then for every $j\ge1$ the function $F_j$ is complex differentiable on its domain $U_j$ as a function of $j+1$ variables, and for every $z\in D$

$$
w^{(j)}(z)=F_j\bigl(z,w(z),w'(z),\ldots,w^{(j-1)}(z)\bigr).
$$

In the pinned Mathlib, `HasFDerivAt.comp_hasDerivAt` is the chain rule for a complex differentiable function of several variables along a holomorphic curve, here the curve $z\mapsto(z,w(z),\ldots,w^{(j-1)}(z))$.

## Depends on

- [Jet functions of a scalar analytic differential equation](jet-functions-of-a-scalar-analytic-equation.md)
- [Analytic initial-value problem in the complex domain](analytic-initial-value-problem.md)

## Proof depends on

- [Holomorphic maps of several complex variables are analytic](../several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-of-differentiable-on.md): the partial derivatives of $F_j$ are again holomorphic.

## Sources

- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS GSM 140, author’s preliminary version, §4.1, Theorem 4.3, (4.18)–(4.19), p. 115, obtained there by differentiating the differential equation, with the chain-rule remark after (4.6), p. 112.
