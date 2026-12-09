# Weak maximum principle for nondivergence-form uniformly elliptic operators

A classical subsolution of a uniformly elliptic second-order equation with nonnegative zeroth-order coefficient cannot exceed its positive boundary maximum anywhere in a bounded domain.

Let $U \subseteq \mathbb{R}^n$ be a bounded open set and let $L$ be a nondivergence-form uniformly elliptic operator on $U$ with continuous bounded coefficients $a^{ij}, b^i, c$ on $U$. Let $u \in C^2(U) \cap C(\overline{U})$ satisfy $Lu \le 0$ in $U$.

1. If $c \equiv 0$ in $U$, then

$$
\max_{\overline{U}} u = \max_{\partial U} u.
$$

2. If $c \ge 0$ in $U$, then

$$
\max_{\overline{U}} u \le \max_{\partial U} u^+,
$$

where $u^+ = \max(u, 0)$.

Reversing the sign gives the corresponding weak minimum principle for supersolutions $Lu \ge 0$, generalizing the harmonic weak maximum principle to variable-coefficient elliptic operators. In particular, for $c \ge 0$, the classical Dirichlet problem $Lu = f$ in $U$, $u = g$ on $\partial U$ has at most one solution in $C^2(U) \cap C(\overline{U})$. The proof perturbs $u$ by $\varepsilon e^{\lambda x_1}$ for sufficiently large $\lambda > 0$ so that $L(u + \varepsilon e^{\lambda x_1}) < 0$ prevents any strict interior positive maximum, then lets $\varepsilon \to 0^+$.

## Expansion

Statement prerequisites:

- [Nondivergence-form second-order uniformly elliptic operator](nondivergence-uniformly-elliptic-operator.md)

Proof prerequisites:

- [Nondivergence-form second-order uniformly elliptic operator](nondivergence-uniformly-elliptic-operator.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 6.4.1, Theorems 1 and 2 (Weak maximum principle), pp. 344–346.
- [D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001](https://doi.org/10.1007/978-3-642-61798-0), Section 3.1, Theorem 3.1 and Corollary 3.2, pp. 32–33.
