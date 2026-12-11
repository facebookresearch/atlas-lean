# Global well-posedness and maximum principle for 1D anisotropic nonlocal conservation laws

For a one-dimensional conservation law whose flux $f(\rho)\, v(J_\gamma * \rho)$ depends on a downstream average of the density with a nonincreasing kernel, bounded BV initial data give a unique entropy weak solution obeying the maximum principle, with $L^1$-Lipschitz dependence on the initial datum.

Let $I = [a, b] \subseteq [0, \infty)$. Assume, as in Chiarello–Goatin, **hypotheses (H)**: $f \in C^1(I; [0, \infty))$; $v \in C^2(I; [0, \infty))$ with $v' \le 0$; and for every $\gamma > 0$ a kernel $J_\gamma \in C^1([0, \gamma]; [0, \infty))$ with $J_\gamma' \le 0$ and $\int_0^\gamma J_\gamma(x)\, dx = J_0$, where $J_0$ does not depend on $\gamma$, and $\lim_{\gamma \to \infty} J_\gamma(0) = 0$. Consider

$$
\partial_t \rho + \partial_x\bigl(f(\rho)\, v(J_\gamma * \rho)\bigr) = 0, \quad x \in \mathbb{R},\ t > 0, \qquad (J_\gamma * \rho)(t, x) = \int_x^{x + \gamma} J_\gamma(y - x)\, \rho(t, y)\, dy,
$$

with $\rho(0, \cdot) = \rho_0 \in \mathrm{BV}(\mathbb{R}; I)$. An **entropy weak solution** is a $\rho \in (L^1 \cap L^\infty \cap \mathrm{BV})(\mathbb{R}_+ \times \mathbb{R}; I)$ such that, for all $\kappa \in \mathbb{R}$ and all nonnegative $\varphi \in C_c^1(\mathbb{R}^2)$,

$$
\int_0^\infty \!\! \int_{\mathbb{R}} \Bigl( |\rho - \kappa|\, \varphi_t + \operatorname{sgn}(\rho - \kappa)\bigl(f(\rho) - f(\kappa)\bigr) v(J_\gamma * \rho)\, \varphi_x - \operatorname{sgn}(\rho - \kappa)\, f(\kappa)\, v'(J_\gamma * \rho)\, \partial_x (J_\gamma * \rho)\, \varphi \Bigr) dx\, dt + \int_{\mathbb{R}} |\rho_0(x) - \kappa|\, \varphi(0, x)\, dx \ge 0.
$$

**Theorem (Chiarello–Goatin).** Assume (H) and let $\gamma > 0$.

1. (**Existence, uniqueness and maximum principle.**) For every $\rho_0 \in \mathrm{BV}(\mathbb{R}; I)$ there is a unique entropy weak solution $\rho_\gamma$, and $\min_{\mathbb{R}} \rho_0 \le \rho_\gamma(t, x) \le \max_{\mathbb{R}} \rho_0$ for a.e. $x \in \mathbb{R}$, $t > 0$ (Theorem 1.2).
2. (**$L^1$ stability.**) If $\rho$ and $\sigma$ are entropy weak solutions with initial data $\rho_0$ and $\sigma_0$, then for every $T > 0$

    $$
    \|\rho(t, \cdot) - \sigma(t, \cdot)\|_{L^1} \le e^{K T} \|\rho_0 - \sigma_0\|_{L^1} \qquad \text{for all } t \in [0, T],
    $$

    with the explicit constant $K$ of the source's (2.5) (Theorem 2.1).

For $f(\rho) = \rho$, $v(r) = 1 - r$, $I = [0, 1]$ and a single nonincreasing kernel $w_\eta \in C^1([0, \eta]; [0, \infty))$ with $\int_0^\eta w_\eta(x)\, dx = 1$, Blandin and Goatin had earlier proved existence of a weak entropy solution satisfying the same maximum principle (Theorem 1), adding: "Yet, we can not provide a uniqueness result."

## Depends on

- [Nonlocal scalar conservation law with convolution-dependent velocity](nonlocal-scalar-conservation-law.md)
- [Kružkov entropy solution of a multidimensional scalar conservation law](../scalar-conservation-laws-and-entropy-solutions/kruzkov-entropy-solution.md)

## Proof depends on

- [Nonlocal scalar conservation law with convolution-dependent velocity](nonlocal-scalar-conservation-law.md)
- [Kružkov entropy solution of a multidimensional scalar conservation law](../scalar-conservation-laws-and-entropy-solutions/kruzkov-entropy-solution.md)
- [Gronwall inequality in integral form](../../../ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Sources

- [F. A. Chiarello and P. Goatin, Global entropy weak solutions for general non-local traffic flow models with anisotropic kernel, *ESAIM Math. Model. Numer. Anal.* 52 (2018), 163–180](https://doi.org/10.1051/m2an/2017066), Section 1: eqs. (1.1)–(1.4), hypotheses (H), Definition 1.1 and Theorem 1.2; Section 2, Theorem 2.1 and eq. (2.5).
- [S. Blandin and P. Goatin, Well-posedness of a conservation law with non-local flux arising in traffic flow modeling, *Numer. Math.* 132 (2016), 217–241](https://doi.org/10.1007/s00211-015-0717-6), Section 2, Definitions 1 and 2 and Theorem 1 (numbering of hal-00954527).
