# Cahn-Hilliard tumour model: global weak solutions

This page concerns a diffuse interface model of tumour growth: a Cahn-Hilliard equation with source terms coupled to a reaction-diffusion equation for a nutrient, with chemotaxis and active transport. It asks whether the model has weak solutions on every finite time interval.

**Model.** Let $d \ge 1$ and let $\Omega \subset \mathbb{R}^d$ be a bounded Lipschitz domain with boundary $\Gamma$ and outer normal $\nu$. For a time $T > 0$, the order parameter $\varphi$ ($\varphi = 1$ tumour, $\varphi = -1$ healthy tissue), chemical potential $\mu$ and nutrient concentration $\sigma$ satisfy

$$
\begin{aligned}
\partial_t \varphi &= \operatorname{div}\big(m(\varphi) \nabla \mu\big) + (\lambda_p \sigma - \lambda_a)\, h(\varphi),\\
\mu &= A\, \Psi'(\varphi) - B\, \Delta \varphi - \chi_\varphi\, \sigma,\\
\partial_t \sigma &= \operatorname{div}\big(n(\varphi)(\chi_\sigma \nabla \sigma - \chi_\varphi \nabla \varphi)\big) - \lambda_c\, \sigma\, h(\varphi),
\end{aligned}
$$

in $\Omega \times (0, T)$, with $\nabla\varphi \cdot \nu = \nabla \mu \cdot \nu = 0$ and the Robin nutrient supply $n(\varphi)\chi_\sigma \nabla \sigma \cdot \nu = K(\sigma_\infty - \sigma)$ on $\Gamma \times (0,T)$, and initial data $\varphi(0) = \varphi_0$, $\sigma(0) = \sigma_0$. Here $\lambda_p$ (proliferation), $\lambda_a$ (apoptosis), $\lambda_c$ (consumption), $\chi_\varphi$ (chemotaxis and active transport) are non-negative constants, and $\chi_\sigma, A, B, K$ are positive constants. The functions $m$ and $n$ are mobilities, $h$ is an interpolation function, $\Psi$ is a potential with derivative $\Psi'$, and $\sigma_\infty$ is the nutrient supply on $\Gamma$.

**Notation.** $H^1 = H^1(\Omega)$, $L^2 = L^2(\Omega)$, $(H^1)^*$ is the dual space of $H^1$ with duality pairing $\langle \cdot, \cdot \rangle$, and $L^p(0,T;X)$, $H^1(0,T;X)$ are the Bochner spaces of functions of time with values in a space $X$. A weak solution on $(0,T)$ is a triple $(\varphi, \mu, \sigma)$ in the spaces of the theorem below, with $\varphi(0) = \varphi_0$ and $\sigma(0) = \sigma_0$, such that for a.e. $t \in (0,T)$ and all $\zeta \in H^1$

$$
\begin{aligned}
\langle \partial_t \varphi, \zeta \rangle &= \int_\Omega -m(\varphi) \nabla \mu \cdot \nabla \zeta + (\lambda_p \sigma - \lambda_a) h(\varphi) \zeta \, dx,\\
\int_\Omega \mu \zeta \, dx &= \int_\Omega A \Psi'(\varphi) \zeta + B \nabla \varphi \cdot \nabla \zeta - \chi_\varphi \sigma \zeta \, dx,\\
\langle \partial_t \sigma, \zeta \rangle &= \int_\Omega -n(\varphi)(\chi_\sigma \nabla \sigma - \chi_\varphi \nabla \varphi) \cdot \nabla \zeta - \lambda_c \sigma h(\varphi) \zeta \, dx + \int_\Gamma K(\sigma_\infty - \sigma) \zeta \, d\mathcal{H}^{d-1},
\end{aligned}
$$

where $\mathcal{H}^{d-1}$ is the $(d-1)$-dimensional Hausdorff measure on $\Gamma$. The initial conditions are meaningful because $L^2(0,T;H^1) \cap H^1(0,T;(H^1)^*)$ embeds into $C([0,T];L^2)$.

**Hypotheses.** $\varphi_0 \in H^1$, $\sigma_0 \in L^2$, and, for the time $T > 0$ considered, $\sigma_\infty \in L^2(0,T; L^2(\Gamma))$. The mobilities and interpolation function are continuous with $m_0 \le m \le m_1$, $n_0 \le n \le n_1$, $0 \le h \le h_\infty$ for positive constants $m_0, m_1, n_0, n_1, h_\infty$. The potential $\Psi \in C^{1,1}(\mathbb{R})$ is non-negative with $\Psi(t) \ge R_1 |t|^2 - R_2$ and $|\Psi'(t)| \le R_3(1 + |t|)$ for all $t \in \mathbb{R}$ and positive constants $R_1, R_2, R_3$, and the cross-diffusion is dominated by the potential:

$$
A > \frac{2 \chi_\varphi^2}{\chi_\sigma R_1}.
$$

**Theorem.** (Global weak solutions.) For every $T > 0$ there exists a weak solution with

$$
\varphi \in L^\infty(0,T; H^1) \cap H^1(0,T; (H^1)^*), \quad \mu \in L^2(0,T; H^1), \quad \sigma \in L^2(0,T; H^1) \cap L^\infty(0,T; L^2) \cap H^1(0,T; (H^1)^*).
$$

## Expansion

Without source terms the system dissipates a Ginzburg-Landau energy built from $A\Psi(\varphi) + \tfrac{B}{2}|\nabla\varphi|^2$ and a quadratic nutrient part, but the source terms $(\lambda_p\sigma - \lambda_a)h(\varphi)$ break the usual Lyapunov structure, and testing the $\varphi$-equation with $\mu$ produces a term $\int (\lambda_p \sigma - \lambda_a) h(\varphi)\mu$ with no sign. The proof controls the mean of $\mu$ via the equation for $\mu$ tested with $1$, then uses the quadratic lower bound on $\Psi$ and the condition $A > 2\chi_\varphi^2/(\chi_\sigma R_1)$ to absorb the cross term $\chi_\varphi \sigma \varphi$ into the potential and nutrient energies; a Gronwall inequality in integral form closes the a priori bound. Existence follows by Galerkin approximation and Aubin-Lions compactness.

## Depends on

None.

## Proof depends on

- [Gronwall inequality in integral form](../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Sources

- Harald Garcke and Kei Fong Lam, "Well-posedness of a Cahn--Hilliard system modelling tumour growth with chemotaxis and active transport", arXiv (2015), arXiv:1511.06143, Theorem 2.1, <https://doi.org/10.48550/arXiv.1511.06143>.
