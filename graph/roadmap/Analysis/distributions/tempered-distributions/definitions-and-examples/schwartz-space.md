# Schwartz functions and their seminorm topology

Let $n$ be a positive integer. A *multi-index* is an $n$-tuple $\alpha=(\alpha_1,\dots,\alpha_n)\in\mathbb Z_+^n$ of nonnegative integers. For $x=(x_1,\dots,x_n)\in\mathbb R^n$ write $x^\alpha=x_1^{\alpha_1}\cdots x_n^{\alpha_n}$ and $\partial^\alpha=(\partial/\partial x_1)^{\alpha_1}\cdots(\partial/\partial x_n)^{\alpha_n}$. For a smooth (infinitely differentiable) function $\varphi\colon\mathbb R^n\to\mathbb C$ and multi-indices $\alpha,\beta$, put

$$
p_{\alpha,\beta}(\varphi)=\sup_{x\in\mathbb R^n}\bigl|x^\alpha\,\partial^\beta\varphi(x)\bigr|\in[0,\infty],
$$

also written $\|\varphi\|_{\alpha,\beta}$.

The *Schwartz space* $\mathcal S(\mathbb R^n)$, or $\mathcal S$, is the set of smooth functions $\varphi\colon\mathbb R^n\to\mathbb C$ with $p_{\alpha,\beta}(\varphi)<\infty$ for every pair of multi-indices $\alpha,\beta\in\mathbb Z_+^n$; its elements are *Schwartz functions*. Use the pointwise vector operations. At $\varphi$, a neighbourhood basis is obtained by choosing finitely many pairs $(\alpha_i,\beta_i)$ and $\varepsilon>0$, and requiring $p_{\alpha_i,\beta_i}(\psi-\varphi)<\varepsilon$ for each chosen pair.

## Depends on

- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Sources

- J. K. Hunter and B. Nachtergaele, *Applied Analysis*, World Scientific, 2001, author-hosted chapter: [Chapter 11, §11.1, (11.3) and Definition 11.1, pp. 287–288](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=2), and [the neighbourhood basis after Definition 11.2 and (11.5), pp. 289–290](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=3).
