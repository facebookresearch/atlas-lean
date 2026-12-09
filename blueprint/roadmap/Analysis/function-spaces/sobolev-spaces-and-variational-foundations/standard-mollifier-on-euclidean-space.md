# Standard Friedrichs mollifier on Euclidean space

For $n \ge 1$, the standard Friedrichs mollifier is a compactly supported smooth radial kernel whose rescalings form a smooth approximate identity on $\mathbb{R}^n$.

Define $\eta \in C_c^\infty(\mathbb{R}^n)$ by

$$
\eta(x) = \begin{cases} C_n \exp\!\bigl(-\tfrac{1}{1 - |x|^2}\bigr), & |x| < 1, \\ 0, & |x| \ge 1, \end{cases}
$$

where $C_n > 0$ is chosen so that $\int_{\mathbb{R}^n} \eta(x)\,dx = 1$. For each $\varepsilon > 0$, define the rescaled kernel $\eta_\varepsilon(x) = \varepsilon^{-n} \eta(x / \varepsilon)$, which is nonnegative, supported in $\overline{B(0, \varepsilon)}$, and satisfies $\int_{\mathbb{R}^n} \eta_\varepsilon(x)\,dx = 1$.

Given an open set $U \subseteq \mathbb{R}^n$, set $U_\varepsilon = \{x \in U : \operatorname{dist}(x, \partial U) > \varepsilon\}$ (with $U_\varepsilon = \mathbb{R}^n$ when $U = \mathbb{R}^n$). For any $u \in L^1_{\mathrm{loc}}(U)$, its $\varepsilon$-mollification $u_\varepsilon : U_\varepsilon \to \mathbb{R}$ is

$$
u_\varepsilon(x) = (\eta_\varepsilon * u)(x) = \int_U \eta_\varepsilon(x - y) u(y)\,dy = \int_{B(0,\varepsilon)} \eta_\varepsilon(y) u(x - y)\,dy.
$$

## Expansion

Statement prerequisites:

- [Test function on an open set](../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

Proof prerequisites:

- [Test function on an open set](../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Appendix C.5, pp. 713–714.
- [H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer, 2011](https://doi.org/10.1007/978-0-387-70914-7), Section 4.4, pp. 108–110.
