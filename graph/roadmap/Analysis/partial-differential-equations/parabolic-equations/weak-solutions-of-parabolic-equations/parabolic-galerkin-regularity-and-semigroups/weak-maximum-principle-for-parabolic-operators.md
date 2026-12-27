# Weak maximum principle for second-order uniformly parabolic operators

A classical subsolution of a second-order uniformly parabolic equation with nonnegative zeroth-order coefficient on a bounded space-time cylinder cannot exceed the maximum of its positive part on the parabolic boundary.

Let $U \subseteq \mathbb{R}^n$ be a nonempty bounded open set, let $T > 0$, let $U_T = U \times (0, T]$, and let $\Gamma_T = \overline{U_T} \setminus U_T$ be the parabolic boundary. Let $Lu = -\sum_{i,j=1}^n a^{ij}(x, t) u_{x_i x_j} + \sum_{i=1}^n b^i(x, t) u_{x_i} + c(x, t) u$ be uniformly elliptic with symmetric $a^{ij} = a^{ji}$ (dropping continuity and boundedness of the coefficients $a^{ij}, b^i, c$ is derived here). Suppose $u \in C^{2,1}(U_T) \cap C(\overline{U_T})$ satisfies $u_t + Lu \le 0$ in $U_T$.

1. If $c \equiv 0$ in $U_T$, then

$$
\max_{\overline{U_T}} u = \max_{\Gamma_T} u.
$$

2. If $c \ge 0$ in $U_T$, then

$$
\max_{\overline{U_T}} u \le \max_{\Gamma_T} u^+,
$$

where $u^+ = \max(u, 0)$.

## Expansion

Statement prerequisites:

- [Space-time cylinder](../cylinder.md)
- [Parabolic boundary of a space-time cylinder](../../heat-equation/parabolic-boundary.md)

Proof prerequisites:

- [Space-time cylinder](../cylinder.md)
- [Parabolic boundary of a space-time cylinder](../../heat-equation/parabolic-boundary.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 7.1.4, Theorems 8 and 9 (Weak maximum principle for parabolic equations), pp. 390–392.
