# Lions–Magenes continuity and energy identity for Bochner–Sobolev spaces

Every function in $L^2(0, T; H^1_0(U))$ whose distributional time derivative belongs to $L^2(0, T; H^{-1}(U))$ has a continuous $L^2(U)$-valued representative and satisfies the weak energy differentiation formula.

Let $n$ be a natural number and let $T > 0$. Then there is a constant $C > 0$ such that the following holds for every open set $U \subseteq \mathbb{R}^n$, with $H^{-1}(U) = (H^1_0(U))'$ equipped with its dual operator norm, and every $u \in L^2(0, T; H^1_0(U))$ with weak time derivative $u' \in L^2(0, T; H^{-1}(U))$:

1. After possibly being redefined on a set of measure zero in $[0, T]$, $u \in C([0, T]; L^2(U))$, and

$$
\sup_{0 \le t \le T} \|u(t)\|_{L^2(U)} \le C \bigl(\|u\|_{L^2(0, T; H^1_0(U))} + \|u'\|_{L^2(0, T; H^{-1}(U))}\bigr).
$$

2. The scalar map $t \mapsto \|u(t)\|_{L^2(U)}^2$ is absolutely continuous on $[0, T]$, with

$$
\frac{d}{dt} \|u(t)\|_{L^2(U)}^2 = 2 \langle u'(t), u(t) \rangle_{H^{-1}(U), H^1_0(U)}
$$

for almost every $t \in (0, T)$.

## Expansion

Statement prerequisites:

- [Sobolev space $H^1_0(U)$](../../weak-solutions-of-elliptic-equations/mem-h10-on.md)
- [Class `L^q(0, T; W^{k,p}(U))`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-lq-sobolev.md)
- [Class `C((0, T); H^k(U))`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-csobolev.md)
- [Growth bound for a candidate $H^{-1}(U)$ functional](hminus1-norm.md)
- [Scalar time norm of a candidate $L^2(0, T; H^{-1}(U))$ field](l2-hminus1-norm.md)
- [Class $L^2(0, T; H^{-1}(U))$ for representatives](mem-l2-hminus1.md)
- [Weak time derivative in the $H^{-1}$ sense](is-weak-time-deriv-hminus1-on.md)

Proof prerequisites:

- [Sobolev space $H^1_0(U)$](../../weak-solutions-of-elliptic-equations/mem-h10-on.md)
- [Class `L^q(0, T; W^{k,p}(U))`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-lq-sobolev.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 5.9.2, Theorem 3 (More calculus), pp. 303–305.
- J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*, Vol. I, Springer, 1972, Chapter 1, Theorem 3.1, p. 19.
