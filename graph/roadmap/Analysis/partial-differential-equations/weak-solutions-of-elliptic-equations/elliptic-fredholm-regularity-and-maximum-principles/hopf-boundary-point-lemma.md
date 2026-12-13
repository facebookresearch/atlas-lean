# Hopf's boundary-point lemma

At a strict boundary maximum where an interior tangent ball exists, a subsolution of a uniformly elliptic equation with nonnegative zeroth-order coefficient has a strictly positive outward normal derivative, provided the zeroth-order coefficient vanishes identically or the maximum is nonnegative.

Let $n \ge 1$ and let $U \subseteq \mathbb{R}^n$ be a bounded open set. Let $L$ act on $u \in C^2(U)$ by

$$
Lu = -\sum_{i,j=1}^n a^{ij} u_{x_i x_j} + \sum_{i=1}^n b^i u_{x_i} + c\, u \quad \text{in } U,
$$

with coefficients $a^{ij}, b^i, c$ continuous and bounded on $U$, $a^{ij} = a^{ji}$, and $c \ge 0$ in $U$, and let $L$ be uniformly elliptic: there is $\theta > 0$ with $\theta |\xi|^2 \le \sum_{i,j} a^{ij}(x) \xi_i \xi_j$ for all $x \in U$ and $\xi \in \mathbb{R}^n$. Let $u \in C^2(U) \cap C^1(\overline{U})$ satisfy $Lu \le 0$ in $U$. Suppose $x^0 \in \partial U$ satisfies:

1. $u(x^0) > u(x)$ for all $x \in U$;
2. $U$ satisfies the interior ball condition at $x^0$: there exists an open ball $B = B(y, r) \subset U$ with $r > 0$ and $x^0 \in \partial B$;
3. either $c \equiv 0$ in $U$, or $u(x^0) \ge 0$.

Then the derivative of $u$ within $\overline{U}$ at $x^0$, in the direction of the outward radial normal $\nu = (x^0 - y)/r$ of the tangent ball, satisfies

$$
\frac{\partial u}{\partial \nu}(x^0) > 0.
$$

## Expansion

Statement prerequisites:

- [Nondivergence-form second-order uniformly elliptic operator](nondivergence-uniformly-elliptic-operator.md)

Proof prerequisites:

- [Weak maximum principle for nondivergence-form uniformly elliptic operators](weak-maximum-principle-for-nondivergence-elliptic.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 6.4.2, Hopf's Lemma, pp. 347–349.
- [D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001](https://doi.org/10.1007/978-3-642-61798-0), Section 3.2, Lemma 3.4, p. 34.
