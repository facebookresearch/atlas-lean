# Quasi-static tumour model: global weak solutions

This page concerns a quasi-static variant of the Cahn-Hilliard-nutrient tumour model with chemotaxis and active transport, in which the nutrient solves an elliptic equation at each time. It asks whether this system has weak solutions on every finite time interval, and how regular the nutrient is.

**Model.** Let $\Omega \subset \mathbb{R}^d$ be a bounded Lipschitz domain with boundary $\Gamma$ and outer normal $\nu$. The order parameter $\varphi$ ($\varphi = 1$ tumour, $\varphi = -1$ healthy tissue), chemical potential $\mu$ and nutrient concentration $\sigma$ satisfy the quasi-static system

$$
\begin{aligned}
\partial_t \varphi &= \operatorname{div}\big(m(\varphi) \nabla \mu\big) + (\lambda_p \sigma - \lambda_a)\, h(\varphi),\\
\mu &= A\, \Psi'(\varphi) - B\, \Delta \varphi - \chi_\varphi\, \sigma,\\
0 &= \operatorname{div}\big(D(\varphi) \nabla \sigma\big) - \eta \operatorname{div}\big(D(\varphi) \nabla \varphi\big) - \lambda_c\, \sigma\, h(\varphi),
\end{aligned}
$$

in $\Omega \times (0, T)$, with $\nabla\varphi \cdot \nu = \nabla \mu \cdot \nu = 0$ and $D(\varphi) \nabla \sigma \cdot \nu = K(\sigma_\infty - \sigma)$ on $\Gamma \times (0,T)$, initial datum $\varphi(0) = \varphi_0$ and no initial datum for $\sigma$. Here $\lambda_p$ (proliferation), $\lambda_a$ (apoptosis), $\lambda_c$ (consumption), $\chi_\varphi$ (chemotaxis) are non-negative, $A, B, K > 0$, $\eta > 0$ is a constant (it controls active transport), and $D \in C^0(\mathbb{R})$ is a mobility with $D_0 \le D \le D_1$ for positive constants $D_0, D_1$. The function $m$ is a mobility, $h$ is an interpolation function, $\Psi$ is a potential and $\sigma_\infty$ is the nutrient supply on $\Gamma$.

**Notation.** $H^1 = H^1(\Omega)$, $(H^1)^*$ is the dual space of $H^1$ with duality pairing $\langle \cdot, \cdot \rangle$, and $L^p(0,T;X)$, $H^1(0,T;X)$ are the Bochner spaces of functions of time with values in a space $X$. A weak solution is a triple $(\varphi, \mu, \sigma)$ in the spaces of the theorem below, with $\varphi(0) = \varphi_0$, such that for a.e. $t \in (0,T)$ and all $\zeta \in H^1$

$$
\begin{aligned}
\langle \partial_t \varphi, \zeta \rangle &= \int_\Omega -m(\varphi) \nabla \mu \cdot \nabla \zeta + (\lambda_p \sigma - \lambda_a) h(\varphi) \zeta \, dx,\\
\int_\Omega \mu \zeta \, dx &= \int_\Omega A \Psi'(\varphi) \zeta + B \nabla \varphi \cdot \nabla \zeta - \chi_\varphi \sigma \zeta \, dx,\\
\int_\Gamma K(\sigma_\infty - \sigma) \zeta \, d\mathcal{H}^{d-1} &= \int_\Omega D(\varphi)(\nabla \sigma - \eta \nabla \varphi) \cdot \nabla \zeta + \lambda_c \sigma h(\varphi) \zeta \, dx,
\end{aligned}
$$

where $\mathcal{H}^{d-1}$ is the $(d-1)$-dimensional Hausdorff measure on $\Gamma$.

**Hypotheses.** $\varphi_0 \in H^1$, $\sigma_\infty \in L^2(0,T; L^2(\Gamma))$. The mobility and interpolation function are continuous with $m_0 \le m \le m_1$ and $0 \le h \le h_\infty$ for positive constants $m_0, m_1, h_\infty$. The potential $\Psi \in C^{1,1}(\mathbb{R})$ is non-negative with $\Psi(t) \ge R_1 |t|^2 - R_2$ and $|\Psi'(t)| \le R_3(1 + |t|)$ for positive constants $R_1, R_2, R_3$. The constant $A > 0$ is arbitrary.

**Theorem.** (Quasi-static nutrient, item 1, Theorem 2.3.) For every $T > 0$ there exists a weak solution with $\sigma, \mu \in L^2(0,T; H^1)$ and $\varphi \in L^\infty(0,T; H^1) \cap H^1(0,T; (H^1)^*)$; if moreover $\sigma_\infty \in L^\infty(0,T; L^2(\Gamma))$, then $\sigma \in L^\infty(0,T; H^1)$.

## Depends on

None.

## Proof depends on

- [Gronwall inequality in integral form](../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Sources

- Harald Garcke and Kei Fong Lam, "Well-posedness of a Cahn--Hilliard system modelling tumour growth with chemotaxis and active transport", arXiv (2015), arXiv:1511.06143, Theorem 2.3, <https://doi.org/10.48550/arXiv.1511.06143>.
