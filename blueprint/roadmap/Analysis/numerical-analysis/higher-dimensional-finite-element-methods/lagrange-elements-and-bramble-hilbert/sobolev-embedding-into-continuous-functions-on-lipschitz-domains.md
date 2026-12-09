# Sobolev embedding into continuous functions on bounded Lipschitz domains

In the supercritical regime $s > d / p$ (or $s \ge d$ when $p = 1$), every function in $W^{s,p}(D)$ on a nonempty bounded Lipschitz domain has a continuous representative on $\overline{D}$, making pointwise nodal evaluation continuous on simplices and polyhedral cells.

Let $d \ge 1$, let $D \subset \mathbb{R}^d$ be a nonempty bounded open Lipschitz domain (in particular, any nondegenerate $d$-simplex $T$), let $1 \le p \le \infty$, and let $s \ge 1$ be an integer satisfying either $s > d / p$ (for $1 < p \le \infty$) or $s \ge d$ (for $p = 1$). Then $W^{s,p}(D)$ embeds continuously into $C^0(\overline{D})$: every $u \in W^{s,p}(D)$ agrees almost everywhere with a unique continuous function on $\overline{D}$, and there exists $C = C(d, s, p, D) > 0$ such that

$$
\|u\|_{L^\infty(D)} = \sup_{x \in \overline{D}} |u(x)| \le C \, \|u\|_{W^{s,p}(D)} \qquad \text{for all } u \in W^{s,p}(D),
$$

the supremum being the attained maximum since $\overline{D}$ is compact and nonempty.

In particular, on a reference simplex $\hat{T} \subset \mathbb{R}^d$, $H^2(\hat{T}) \hookrightarrow C^0(\hat{T})$ for $d \in \{1, 2, 3\}$, justifying continuity of Lagrange point-evaluation degrees of freedom on finite-element meshes.

## Expansion

Statement prerequisites:

- [Sobolev class `W^{k,p}(U)`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [Bounded Lipschitz domain](../../../partial-differential-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)

Proof prerequisites:

- [Sobolev class `W^{k,p}(U)`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [Bounded Lipschitz domain](../../../partial-differential-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)

## Sources

- [S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008](https://doi.org/10.1007/978-0-387-75934-0), Chapter 1, Section 1.4 (Sobolev's Inequality), p. 32, and Chapter 4, Section 4.3, pp. 101–104.
