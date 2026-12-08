# Strong maximum principle for uniformly parabolic operators

A classical subsolution of a second-order uniformly parabolic equation with nonnegative zeroth-order coefficient on a connected cylinder that attains a nonnegative maximum at an interior or top-boundary point must be constant at all earlier times.

Let $U \subseteq \mathbb{R}^n$ be a bounded, connected, open set, let $T > 0$, let $U_T = U \times (0, T]$, and let $\Gamma_T = \overline{U_T} \setminus U_T$ be the parabolic boundary. Let $Lu = -\sum_{i,j} a^{ij}(x,t) u_{x_i x_j} + \sum_i b^i(x,t) u_{x_i} + c(x,t) u$ be uniformly elliptic with symmetric $a^{ij} = a^{ji}$ and continuous bounded coefficients on $U_T$. Suppose $u \in C^{2,1}(U_T) \cap C(\overline{U_T})$ satisfies $u_t + Lu \le 0$ in $U_T$.

1. If $c \equiv 0$ in $U_T$ and $u$ attains its maximum $M = \max_{\overline{U_T}} u$ at $(x_0, t_0) \in U_T$, then $u(x, t) = M$ for all $(x, t) \in U \times (0, t_0]$.
2. If $c \ge 0$ in $U_T$ and $u$ attains a nonnegative maximum $M = \max_{\overline{U_T}} u \ge 0$ at $(x_0, t_0) \in U_T$, then $u(x, t) = M$ for all $(x, t) \in U \times (0, t_0]$.

In contrast to the elliptic strong maximum principle, constancy propagates only backward in time ($t \le t_0$) and horizontally across $U$, not forward to $t > t_0$. Nirenberg's proof uses a parabolic barrier on a tilted space-time ellipsoid together with the general parabolic weak maximum principle and connectedness of $U$.

## Expansion

Statement prerequisites:

- [Space-time cylinder](../cylinder.md)
- [Parabolic boundary of a space-time cylinder](../../heat-equation/parabolic-boundary.md)
- [Weak maximum principle for second-order uniformly parabolic operators](weak-maximum-principle-for-parabolic-operators.md)

Proof prerequisites:

- [Weak maximum principle for second-order uniformly parabolic operators](weak-maximum-principle-for-parabolic-operators.md)
- [Parabolic boundary of a space-time cylinder](../../heat-equation/parabolic-boundary.md)

## Sources

- [L. Nirenberg, A strong maximum principle for parabolic equations, *Comm. Pure Appl. Math.* 6 (1953), 167–177](https://doi.org/10.1002/cpa.3160060202), Theorems 1 and 2, pp. 167–177.
- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 7.1.4, Theorems 11 and 12, pp. 394–397.
