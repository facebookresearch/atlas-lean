# Stein's universal Sobolev extension theorem on Lipschitz domains

On a bounded Lipschitz (minimally smooth) domain, a single linear extension operator maps $W^{k,p}(U)$ boundedly into $W^{k,p}(\mathbb{R}^n)$ simultaneously for all regularity orders $k \ge 0$ and all $1 \le p \le \infty$.

Let $U \subseteq \mathbb{R}^n$ be a bounded open domain with Lipschitz boundary (more generally, a minimally smooth domain in the sense of Stein). There exists a single linear operator $E$ defined on the sum $\sum_{k \ge 0, 1 \le p \le \infty} W^{k,p}(U)$ of the Sobolev spaces (the finite sums of their elements, a vector space of functions on $U$) such that:

1. $Eu|_U = u$ almost everywhere on $U$;
2. for every integer $k \ge 0$ and every $1 \le p \le \infty$, $E$ restricts to a bounded linear operator $E : W^{k,p}(U) \to W^{k,p}(\mathbb{R}^n)$ with

$$
\|Eu\|_{W^{k,p}(\mathbb{R}^n)} \le C(k, p, U) \|u\|_{W^{k,p}(U)}.
$$

Unlike finite-order reflection across $C^k$ charts, the operator $E$ does not depend on $k$ or $p$ and handles domains with corners, including Lipschitz polygons and polyhedra.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Bounded Lipschitz domain](../../partial-differential-equations/elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)

## Proof depends on

- [Sobolev extension theorem on bounded C¹ domains](sobolev-extension-theorem.md)
- [Bounded Lipschitz domain](../../partial-differential-equations/elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)

## Expansion

A complete decomposition requires separate pages for: (1) regularized distance $\delta(x)$ to $\overline{U}$ comparable to $\operatorname{dist}(x, \overline{U})$ with $|D^\alpha \delta(x)| \le C_\alpha \delta(x)^{1-|\alpha|}$ on $U^c$; (2) the rapidly decaying continuous weight $\psi : [1, \infty) \to \mathbb{R}$ satisfying $\int_1^\infty \psi(\lambda)\,d\lambda = 1$ and vanishing moments $\int_1^\infty \lambda^m \psi(\lambda)\,d\lambda = 0$ for all $m \ge 1$; (3) the local half-space extension integral $(E_0 f)(x', x_n) = \int_1^\infty f(x', x_n + \lambda \delta^*(x)) \psi(\lambda)\,d\lambda$ for a special Lipschitz domain; (4) Hardy's inequality bounds establishing $W^{k,p}$ continuity for all $k \ge 0$ and $1 \le p \le \infty$; and (5) partition-of-unity assembly on bounded Lipschitz domains.

## Sources

- [E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton Univ. Press, 1970](https://doi.org/10.1515/9781400883882), Chapter VI, Section 3.1, Theorem 5, pp. 181–192.
