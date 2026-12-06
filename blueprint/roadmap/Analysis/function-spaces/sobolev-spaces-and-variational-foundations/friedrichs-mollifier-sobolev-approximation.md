# Local smooth approximation of Sobolev functions by mollification

Mollifying a Sobolev function on an open domain produces smooth functions whose classical derivatives agree with the mollified weak derivatives and converge locally in the Sobolev norm.

Let $U \subseteq \mathbb{R}^n$ be open, let $k \ge 1$ be an integer, let $1 \le p < \infty$, and let $u \in W^{k,p}(U)$. For every $\varepsilon > 0$, let $u_\varepsilon = \eta_\varepsilon * u$ on $U_\varepsilon = \{x \in U : \operatorname{dist}(x, \partial U) > \varepsilon\}$. Then:

1. $u_\varepsilon \in C^\infty(U_\varepsilon)$ for every $\varepsilon > 0$.
2. For every multi-index $\alpha$ with $|\alpha| \le k$ and every $x \in U_\varepsilon$,

$$
D^\alpha u_\varepsilon(x) = (\eta_\varepsilon * D^\alpha u)(x).
$$

3. For every open subset $V \subset\subset U$ (meaning $\overline{V}$ is compact and $\overline{V} \subset U$), one has $V \subseteq U_\varepsilon$ for all $0 < \varepsilon < \operatorname{dist}(V, \partial U)$, and

$$
\lim_{\varepsilon \to 0^+} \|u_\varepsilon - u\|_{W^{k,p}(V)} = 0.
$$

For $p = \infty$, properties (1) and (2) still hold, while norm convergence in (3) fails in general and is replaced by local weak-* convergence.

## Depends on

- [Standard Friedrichs mollifier on Euclidean space](standard-mollifier-on-euclidean-space.md)
- [Sobolev class `W^{k,p}(U)`](../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [Weak derivative of order `m` on a set](../sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)

## Proof depends on

- [Standard Friedrichs mollifier on Euclidean space](standard-mollifier-on-euclidean-space.md)
- [Sobolev class `W^{k,p}(U)`](../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [Weak derivative of order `m` on a set](../sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 5.3.1, Theorem 1 (Local approximation by smooth functions), pp. 264–265.
- [D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001](https://doi.org/10.1007/978-3-642-61798-0), Section 7.2, Lemma 7.3, p. 148.
