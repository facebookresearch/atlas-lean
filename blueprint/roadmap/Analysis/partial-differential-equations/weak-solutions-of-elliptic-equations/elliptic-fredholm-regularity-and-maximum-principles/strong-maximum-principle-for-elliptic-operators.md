# Strong maximum principle for uniformly elliptic operators

A classical subsolution of a uniformly elliptic second-order equation with nonnegative zeroth-order coefficient on a connected domain cannot attain a nonnegative interior maximum without being constant throughout the domain.

Let $U \subseteq \mathbb{R}^n$ be a bounded, connected, open set, and let $L$ be a nondivergence-form uniformly elliptic operator on $U$ with continuous bounded coefficients $a^{ij}, b^i, c$. Let $u \in C^2(U) \cap C(\overline{U})$ satisfy $Lu \le 0$ in $U$.

1. If $c \equiv 0$ in $U$ and $u$ attains its maximum over $\overline{U}$ at an interior point $x^0 \in U$, then $u$ is constant in $U$.
2. If $c \ge 0$ in $U$ and $u$ attains a nonnegative maximum $M = \max_{\overline{U}} u \ge 0$ at an interior point $x^0 \in U$, then $u$ is constant in $U$.

When $c \ge 0$ is not identically zero, the nonnegativity hypothesis $M \ge 0$ cannot be dropped: for $Lu = -u'' + u$ on $(-1, 1)$, the negative function $u(x) = -\cosh x$ satisfies $Lu = 0$ and attains its strict maximum $-1 < 0$ at the interior point $x = 0$. The proof applies Hopf's lemma to a maximal ball inside $\{u < M\}$ tangent to $\{u = M\}$.

## Depends on

- [Nondivergence-form second-order uniformly elliptic operator](nondivergence-uniformly-elliptic-operator.md)

## Proof depends on

- [Hopf's boundary-point lemma](hopf-boundary-point-lemma.md)
- [Weak maximum principle for nondivergence-form uniformly elliptic operators](weak-maximum-principle-for-nondivergence-elliptic.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 6.4.2, Theorems 3 and 4 (Strong maximum principle), pp. 349–351.
- [D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001](https://doi.org/10.1007/978-3-642-61798-0), Section 3.2, Theorem 3.5, p. 35.
