# Colombo–Garavello–Lécureux-Mercier nonlocal macroscopic crowd model

In the Colombo–Garavello–Lécureux-Mercier crowd model the pedestrian density obeys a scalar conservation law in $\mathbb{R}^N$ whose velocity is a speed $v(\rho)$ times a direction $\nu(x) + \mathcal{I}(\rho)(x)$, where $\nu$ is a preferred path and the nonlocal term $\mathcal{I}$ deviates pedestrians away from high averaged densities.

Let $N \ge 1$ and $V, R > 0$. Let $v \in C^2(\mathbb{R}; \mathbb{R})$ be nonincreasing with $v(0) = V$ and $v(R) = 0$, and let $\nu \in (C^2 \cap W^{1,\infty})(\mathbb{R}^N; \mathbb{R}^N)$ with $\operatorname{div} \nu \in (W^{1,1} \cap W^{1,\infty})(\mathbb{R}^N; \mathbb{R})$. Fix $\varepsilon > 0$ and a kernel $\eta \in C_c^3(\mathbb{R}^N; [0, \infty))$ with $\int_{\mathbb{R}^N} \eta(x)\, dx = 1$. For $\rho \in L^1(\mathbb{R}^N; [0, R])$ the **nonlocal deviation** is

$$
\mathcal{I}(\rho) = -\varepsilon\, \frac{\nabla(\rho * \eta)}{\sqrt{1 + \|\nabla(\rho * \eta)\|^2}}.
$$

The **Colombo–Garavello–Lécureux-Mercier crowd model** is the Cauchy problem

$$
\partial_t \rho + \operatorname{div}\Bigl(\rho\, v(\rho)\, \bigl(\nu(x) + \mathcal{I}(\rho)(x)\bigr)\Bigr) = 0, \qquad \rho(0, x) = \rho_0(x),
$$

with $\rho_0 \in L^1(\mathbb{R}^N; [0, R])$. For $T > 0$, a **weak entropy solution** is a $\rho \in C^0([0, T]; L^1(\mathbb{R}^N; \mathbb{R}))$ that is a Kružkov solution of the local Cauchy problem $\partial_t \rho + \operatorname{div}(\rho\, v(\rho)\, w(t, x)) = 0$, $\rho(0, \cdot) = \rho_0$, with the field frozen at $w(t, x) = \nu(x) + \mathcal{I}(\rho(t))(x)$: for all $k \in \mathbb{R}$ and all $\varphi \in C_c^\infty(\,]-\infty, T] \times \mathbb{R}^N; [0, \infty))$,

$$
\int_0^T \!\! \int_{\mathbb{R}^N} \Bigl( |\rho - k|\, \partial_t \varphi + \operatorname{sgn}(\rho - k) \bigl[ \bigl(\rho\, v(\rho) - k\, v(k)\bigr)\, w \cdot \nabla \varphi - k\, v(k)\, (\operatorname{div} w)\, \varphi \bigr] \Bigr)\, dx\, dt + \int_{\mathbb{R}^N} |\rho_0(x) - k|\, \varphi(0, x)\, dx \ge 0.
$$

## Depends on

- [Nonlocal scalar conservation law with convolution-dependent velocity](nonlocal-scalar-conservation-law.md)
- [Kružkov entropy solution of a multidimensional scalar conservation law](../scalar-conservation-laws-and-entropy-solutions/kruzkov-entropy-solution.md)

## Proof depends on

- [Nonlocal scalar conservation law with convolution-dependent velocity](nonlocal-scalar-conservation-law.md)
- [Kružkov entropy solution of a multidimensional scalar conservation law](../scalar-conservation-laws-and-entropy-solutions/kruzkov-entropy-solution.md)

## Sources

- [R. M. Colombo, M. Garavello, and M. Lécureux-Mercier, A class of nonlocal models for pedestrian traffic, *Math. Models Methods Appl. Sci.* 22 (2012), 1150023](https://doi.org/10.1142/S0218202511500230), Section 1, eqs. (1.1)–(1.2); Section 2, Definition 2.1 and hypotheses (v) and (ν); Section 3.1, hypothesis (η) (numbering of arXiv:1104.2985v2).
