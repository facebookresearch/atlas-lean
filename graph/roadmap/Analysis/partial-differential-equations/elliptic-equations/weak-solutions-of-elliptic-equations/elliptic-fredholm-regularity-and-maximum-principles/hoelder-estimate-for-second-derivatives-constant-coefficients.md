# Hölder estimate for the second derivatives by a constant-coefficient elliptic operator

Let $n \ge 1$, $0 < \alpha < 1$ and $0 < \theta \le \Theta$. There is a constant $C = C(n, \alpha, \theta, \Theta)$ such that for every real symmetric matrix $(a^{ij})$ with

$$
\theta |\xi|^2 \le \sum_{i,j} a^{ij} \xi_i \xi_j \le \Theta |\xi|^2 \qquad (\xi \in \mathbb R^n)
$$

and every $u \in C^2(\mathbb R^n)$ whose second derivatives satisfy a Hölder condition with exponent $\alpha$ on $\mathbb R^n$

$$
[D^2 u]_{\alpha; \mathbb R^n} \le C\, \Bigl[ \sum_{i,j} a^{ij} u_{x_i x_j} \Bigr]_{\alpha; \mathbb R^n} ,
$$

where $[g]_{\alpha; \mathbb R^n}$ is the least constant in the Hölder condition for $g$ with exponent $\alpha$. No bound on $u$ or its derivatives is assumed.

## Depends on

- [Hölder space $C^{r,\alpha}(\mathbb{R}^n)$](../../../../function-spaces/sobolev-embedding-theorem/mem-holder.md), for Hölder continuity of the second derivatives

## Proof depends on

- [Compactness of a closed equicontinuous family](../../../../../Topology/uniform-spaces/arzel-ascoli-for-bounded-continuous-functions/compactness-of-a-closed-equicontinuous-family.md)
- [Harmonic functions of polynomial growth on $\mathbb{R}^n$ are polynomials](../../../../potential-theory/regularity-of-harmonic-functions/harmonic-functions-of-polynomial-growth-are-polynomials.md): a harmonic function on $\mathbb R^n$ of growth at most $|x|^{2 + \alpha}$ is a polynomial of degree at most $2$.

## Expansion

A good expansion proves the estimate by contradiction, by scaling a sequence of functions that violate it.

## Sources

- ATLAS, [Harmonic functions of polynomial growth on $\mathbb{R}^n$ are polynomials](../../../../potential-theory/regularity-of-harmonic-functions/harmonic-functions-of-polynomial-growth-are-polynomials.md), for the case of the Laplace equation. The main result is derived here.
