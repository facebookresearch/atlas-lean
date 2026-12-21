# Weak formulation of a second-order linear parabolic initial-boundary-value problem

A weak solution of a second-order divergence-form linear parabolic equation is an $H^1_0$-valued trajectory whose distributional time derivative balances the elliptic bilinear form and forcing in $H^{-1}(U)$.

Let $U \subseteq \mathbb{R}^n$ be a bounded open set, let $T > 0$, and let $U_T = U \times (0, T]$. Given measurable bounded coefficients $a^{ij}, b^i, c \in L^\infty(U_T)$ satisfying uniform ellipticity $\sum_{i,j=1}^n a^{ij}(x, t) \xi_i \xi_j \ge \theta |\xi|^2$ a.e. on $U_T$ for some $\theta > 0$, define for a.e. $t \in (0, T)$ the time-dependent bilinear form

$$
B[u, v; t] = \int_U \Bigl( \sum_{i,j=1}^n a^{ij}(x, t) u_{x_i} v_{x_j} + \sum_{i=1}^n b^i(x, t) u_{x_i} v + c(x, t) u v \Bigr) dx.
$$

Given $f \in L^2(0, T; L^2(U))$ and $g \in L^2(U)$, a function $u \in L^2(0, T; H^1_0(U))$ with $u' \in L^2(0, T; H^{-1}(U))$ is a weak solution of the homogeneous Dirichlet parabolic problem $u_t + L(t) u = f$ in $U_T$, $u = 0$ on $\partial U \times [0, T]$, $u(\cdot, 0) = g$ if:

1. $\langle u'(t), v \rangle_{H^{-1}, H^1_0} + B[u(t), v; t] = (f(t), v)_{L^2(U)}$ for every $v \in H^1_0(U)$ and almost every $t \in (0, T)$;
2. $u(0) = g$ in $L^2(U)$ via the continuous representative in $C([0, T]; L^2(U))$.

## Depends on

- [Space-time cylinder](../cylinder.md)
- [Sobolev space $H^1_0(U)$](../../../elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md)
- [Weak solution of a divergence-form elliptic equation](../../../elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-solution-on.md)
- [Lions–Magenes continuity and energy identity for Bochner–Sobolev spaces](bochner-sobolev-lions-magenes-continuity.md)

## Proof depends on

- [Lions–Magenes continuity and energy identity for Bochner–Sobolev spaces](bochner-sobolev-lions-magenes-continuity.md)
- [Weak solution of a divergence-form elliptic equation](../../../elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-solution-on.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 7.1.1, pp. 371–374.
