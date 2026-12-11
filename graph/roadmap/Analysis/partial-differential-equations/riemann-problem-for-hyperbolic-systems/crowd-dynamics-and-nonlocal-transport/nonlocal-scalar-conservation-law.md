# Nonlocal scalar conservation law with convolution-dependent velocity

A nonlocal scalar conservation law transports a density with a velocity evaluated not at the local density but at its convolution $\rho * \eta$ with a kernel, modeling agents whose speed depends on the density they observe in a neighborhood; in one-dimensional traffic models the kernel looks only downstream.

Let $d \ge 1$ and let $b : \mathbb{R} \to \mathbb{R}^d$ be Lipschitz continuous. The kernel $\eta$ and the initial datum $\rho_0$ are of one of two kinds:

- (**General kernels.**) $\eta \in C_c^\infty(\mathbb{R}^d)$, $\eta \ge 0$, $\eta(x) = 0$ for $|x| \ge 1$ and $\int_{\mathbb{R}^d} \eta(x)\, dx = 1$, and $\rho_0 \in (L^1 \cap L^\infty)(\mathbb{R}^d)$;
- (**Downstream kernels in traffic models.**) $d = 1$, $b = V$ is a speed, $\eta \in (L^1 \cap L^\infty)(\mathbb{R})$ with $\eta \ge 0$, $\operatorname{supp} \eta \subseteq (-\infty, 0]$, $\eta$ nondecreasing on $(-\infty, 0]$ and $\int_{-\infty}^0 \eta(x)\, dx = 1$, and $\rho_0 \in L^\infty(\mathbb{R})$ with $0 \le \rho_0 \le 1$.

The **nonlocal conservation law** is the Cauchy problem

$$
\partial_t \rho + \operatorname{div}\bigl(\rho\; b(\rho * \eta)\bigr) = 0 \quad \text{in } (0, \infty) \times \mathbb{R}^d, \qquad \rho(0, \cdot) = \rho_0,
$$

where $(\rho * \eta)(t, x) = \int_{\mathbb{R}^d} \rho(t, y)\, \eta(x - y)\, dy$ is the convolution in the space variable. For a downstream kernel, $(\rho * \eta)(t, x) = \int_x^{\infty} \eta(x - y)\, \rho(t, y)\, dy$ averages the density ahead of $x$.

A **distributional (weak) solution** is a function $\rho \in L^\infty_{\mathrm{loc}}([0, \infty) \times \mathbb{R}^d)$ such that

$$
\int_0^\infty \!\! \int_{\mathbb{R}^d} \Bigl( \rho\, \partial_t \varphi + \rho\, b(\rho * \eta) \cdot \nabla_x \varphi \Bigr)\, dx\, dt + \int_{\mathbb{R}^d} \rho_0(x)\, \varphi(0, x)\, dx = 0 \qquad \text{for every } \varphi \in C_c^1\bigl([0, \infty) \times \mathbb{R}^d\bigr).
$$

## Depends on

- [Integral weak solution of a scalar conservation law](../scalar-conservation-laws-and-entropy-solutions/weak-solution-of-scalar-conservation-law.md)

## Proof depends on

- [Integral weak solution of a scalar conservation law](../scalar-conservation-laws-and-entropy-solutions/weak-solution-of-scalar-conservation-law.md)

## Sources

- [M. Colombo, G. Crippa, and L. V. Spinolo, On the singular local limit for conservation laws with nonlocal fluxes, *Arch. Ration. Mech. Anal.* 233 (2019), 1131–1167](https://doi.org/10.1007/s00205-019-01375-8), Section 1, eqs. (1.1)–(1.3), and Section 2.2, Proposition 2.3 (distributional solutions) (numbering of arXiv:1710.04547v2).
- [M. Colombo, G. Crippa, E. Marconi, and L. V. Spinolo, Nonlocal traffic models with general kernels: singular limit, entropy admissibility, and convergence rate, *Arch. Ration. Mech. Anal.* 247 (2023), Article 18](https://doi.org/10.1007/s00205-023-01845-0), Section 1, eqs. (1.1), (1.3), (1.5) and (1.6) (numbering of arXiv:2206.03949v1).
- [G. M. Coclite, J.-M. Coron, N. De Nitti, A. Keimer, and L. Pflug, A general result on the approximation of local conservation laws by nonlocal conservation laws: the singular limit problem for exponential kernels, *Ann. Inst. H. Poincaré C Anal. Non Linéaire* 40 (2023), 1205–1223](https://doi.org/10.4171/AIHPC/58), Section 2, Definition 2.1 (weak solution, for the exponential kernel) (numbering of arXiv:2012.13203v1).
