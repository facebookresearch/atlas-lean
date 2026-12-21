# Weak formulation of a second-order linear hyperbolic initial-boundary-value problem

A weak solution of a second-order linear hyperbolic initial-boundary-value problem balances its distributional second time derivative against a time-dependent uniformly elliptic form with symmetric principal part and forcing in $H^{-1}(U)$.

Let $U \subseteq \mathbb{R}^n$ be a bounded open set and let $T > 0$. Let $L(t) u = -\sum_{i,j} \partial_i(a^{ij}(x, t) \partial_j u) + \sum_i b^i(x, t) \partial_i u + c(x, t) u$ be uniformly elliptic with symmetric $a^{ij} = a^{ji} \in C^1(\overline{U_T})$ and $b^i, c \in C^1(\overline{U_T})$, with associated bilinear form $B[u, v; t]$. Given $f \in L^2(0, T; L^2(U))$, $g \in H^1_0(U)$, and $h \in L^2(U)$, a function $u \in L^2(0, T; H^1_0(U))$ with $u' \in L^2(0, T; L^2(U))$ and $u'' \in L^2(0, T; H^{-1}(U))$ is a weak solution of $u_{tt} + L(t) u = f$ in $U_T$, $u = 0$ on $\partial U \times [0, T]$, $u(0) = g$, $u_t(0) = h$ if:

1. $\langle u''(t), v \rangle_{H^{-1}, H^1_0} + B[u(t), v; t] = (f(t), v)_{L^2(U)}$ for every $v \in H^1_0(U)$ and almost every $t \in (0, T)$;
2. $u(0) = g$ in $L^2(U)$ and $u'(0) = h$ in $H^{-1}(U)$ (using the continuous representatives of $u$ and $u'$).

## Depends on

- [Space-time cylinder](../../parabolic-equations/weak-solutions-of-parabolic-equations/cylinder.md)
- [Sobolev space $H^1_0(U)$](../../elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md)
- [Weak solution of a divergence-form elliptic equation](../../elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-solution-on.md)
- [Class `L^q(0, T; W^{k,p}(U))`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-lq-sobolev.md)

## Proof depends on

- [Weak solution of a divergence-form elliptic equation](../../elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-solution-on.md)
- [Sobolev space $H^1_0(U)$](../../elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 7.2.1, pp. 400–402.
