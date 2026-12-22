# Gårding energy inequality for divergence-form elliptic bilinear forms

Any bounded uniformly elliptic second-order divergence-form bilinear form on $H^1_0(U)$ becomes coercive after adding a sufficiently large positive multiple of the $L^2$ inner product.

Let $U \subseteq \mathbb{R}^n$ be a bounded open set, and let

$$
B[u, v] = \int_U \Bigl( \sum_{i,j=1}^n a^{ij} u_{x_i} v_{x_j} + \sum_{i=1}^n b^i u_{x_i} v + c u v \Bigr) dx
$$

with $a^{ij}, b^i, c \in L^\infty(U)$ and uniform ellipticity $\sum_{i,j=1}^n a^{ij}(x) \xi_i \xi_j \ge \theta |\xi|^2$ for almost every $x \in U$, all $\xi \in \mathbb{R}^n$, and a constant $\theta > 0$. Then there exist constants $\alpha > 0$, $\beta > 0$, and $\gamma \ge 0$ depending only on $\theta$ and the $L^\infty$ bounds of the coefficients such that for all $u, v \in H^1_0(U)$:

1. $|B[u, v]| \le \alpha \|u\|_{H^1(U)} \|v\|_{H^1(U)}$;
2. $B[u, u] + \gamma \|u\|_{L^2(U)}^2 \ge \beta \|u\|_{H^1(U)}^2$.

In particular, for every $\mu \ge \gamma$, the shifted bilinear form $B_\mu[u, v] = B[u, v] + \mu (u, v)_{L^2(U)}$ is coercive on $H^1_0(U)$, so by Lax–Milgram the shifted problem $Lu + \mu u = f$ has a unique weak solution in $H^1_0(U)$ for every $f \in H^{-1}(U)$.

## Depends on

- [Weak solution of a divergence-form elliptic equation](../is-weak-solution-on.md)
- [Sobolev space $H^1_0(U)$](../mem-h10-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [Dual Sobolev space H^{-1}(U)](../../../../function-spaces/sobolev-spaces-and-variational-foundations/dual-sobolev-space-h-minus-one.md)

## Proof depends on

- [Poincaré inequality on W^{1,p}_0(U)](../../../../function-spaces/sobolev-spaces-and-variational-foundations/poincare-inequality-for-w1p0.md)
- [Solution of a coercive variational problem](../../../../numerical-analysis/discretization-of-differential-equations/finite-element-methods/c-a-s-lemma/variational-solution.md)
- [Weak solution of a divergence-form elliptic equation](../is-weak-solution-on.md)
- [Sobolev space $H^1_0(U)$](../mem-h10-on.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 6.2.2, Theorems 2 and 3 (Energy estimates and first existence theorem), pp. 317–320.
