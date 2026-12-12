# Hopf's boundary-point lemma

At a strict boundary maximum where an interior tangent ball exists, a subsolution of a uniformly elliptic equation with nonnegative zeroth-order coefficient has a strictly positive outward normal derivative, provided the zeroth-order coefficient vanishes identically or the maximum is nonnegative.

Let $U \subseteq \mathbb{R}^n$ be a bounded open set, let $L$ be a nondivergence-form uniformly elliptic operator with continuous bounded coefficients $a^{ij}, b^i, c$ and $c \ge 0$ in $U$, and let $u \in C^2(U) \cap C^1(\overline{U})$ satisfy $Lu \le 0$ in $U$. Suppose $x^0 \in \partial U$ satisfies:

1. $u(x^0) > u(x)$ for all $x \in U$;
2. $U$ satisfies the interior ball condition at $x^0$: there exists an open ball $B = B(y, r) \subset U$ with $x^0 \in \partial B$;
3. either $c \equiv 0$ in $U$, or $u(x^0) \ge 0$.

Then the derivative of $u$ at $x^0$ along the outward radial normal $\nu = (x^0 - y)/r$ of the tangent ball satisfies

$$
\frac{\partial u}{\partial \nu}(x^0) > 0.
$$

The proof constructs the radial barrier $v(x) = e^{-\alpha |x - y|^2} - e^{-\alpha r^2}$ on the annulus $B(y, r) \setminus \overline{B}(y, r/2)$ with $\alpha > 0$ large enough that $Lv \le 0$, then compares $u + \varepsilon v$ against $u(x^0)$ via the weak maximum principle.

## Expansion

Statement prerequisites:

- [Nondivergence-form second-order uniformly elliptic operator](nondivergence-uniformly-elliptic-operator.md)

Proof prerequisites:

- [Weak maximum principle for nondivergence-form uniformly elliptic operators](weak-maximum-principle-for-nondivergence-elliptic.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 6.4.2, Hopf's Lemma, pp. 347–349.
- [D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001](https://doi.org/10.1007/978-3-642-61798-0), Section 3.2, Lemma 3.4, p. 34.
