# Quasi-static tumour model: continuous dependence

This page concerns a quasi-static variant of the Cahn-Hilliard-nutrient tumour model with chemotaxis and active transport, in which the nutrient solves an elliptic equation at each time. It asks how weak solutions depend on the initial data and on the nutrient supply at the boundary.

**Model.** Let $\Omega \subset \mathbb{R}^d$ be a bounded Lipschitz domain with boundary $\Gamma$ and outer normal $\nu$, and let $T > 0$. The order parameter $\varphi$ ($\varphi = 1$ tumour, $\varphi = -1$ healthy tissue), chemical potential $\mu$ and nutrient concentration $\sigma$ satisfy the quasi-static system

$$
\begin{aligned}
\partial_t \varphi &= \operatorname{div}\big(m(\varphi) \nabla \mu\big) + (\lambda_p \sigma - \lambda_a)\, h(\varphi),\\
\mu &= A\, \Psi'(\varphi) - B\, \Delta \varphi - \chi_\varphi\, \sigma,\\
0 &= \operatorname{div}\big(D(\varphi) \nabla \sigma\big) - \eta \operatorname{div}\big(D(\varphi) \nabla \varphi\big) - \lambda_c\, \sigma\, h(\varphi),
\end{aligned}
$$

in $\Omega \times (0, T)$, with $\nabla\varphi \cdot \nu = \nabla \mu \cdot \nu = 0$ and $D(\varphi) \nabla \sigma \cdot \nu = K(\sigma_\infty - \sigma)$ on $\Gamma \times (0,T)$, initial datum $\varphi(0) = \varphi_0$ and no initial datum for $\sigma$. Here $\lambda_p$ (proliferation), $\lambda_a$ (apoptosis), $\lambda_c$ (consumption), $\chi_\varphi$ (chemotaxis) are non-negative, $A, B, K > 0$, $\eta > 0$ is a constant (it controls active transport), and $D \in C^0(\mathbb{R})$ is a mobility with $D_0 \le D \le D_1$ for positive constants $D_0, D_1$. The function $m$ is a mobility, $h$ is an interpolation function with $0 \le h \le h_\infty$ for a positive constant $h_\infty$, $\Psi \in C^{1,1}(\mathbb{R})$ is a potential and $\sigma_\infty$ is the nutrient supply on $\Gamma$.

**Notation.** $H^1 = H^1(\Omega)$, $L^2 = L^2(\Omega)$, $(H^1)^*$ is the dual space of $H^1$ with duality pairing $\langle \cdot, \cdot \rangle$, and $L^p(0,T;X)$, $H^1(0,T;X)$ are the Bochner spaces of functions of time with values in a space $X$. $\|\cdot\|_{L^2(L^2)}$ is the norm of $L^2(0,T;L^2(\Omega))$, $\|\cdot\|_{L^2(L^2(\Gamma))}$ the norm of $L^2(0,T;L^2(\Gamma))$, and $\|\cdot\|_{L^\infty(H^1)}$ the norm of $L^\infty(0,T;H^1)$. A weak solution is a triple $(\varphi, \mu, \sigma)$ with $\varphi(0) = \varphi_0$ such that for a.e. $t \in (0,T)$ and all $\zeta \in H^1$

$$
\begin{aligned}
\langle \partial_t \varphi, \zeta \rangle &= \int_\Omega -m(\varphi) \nabla \mu \cdot \nabla \zeta + (\lambda_p \sigma - \lambda_a) h(\varphi) \zeta \, dx,\\
\int_\Omega \mu \zeta \, dx &= \int_\Omega A \Psi'(\varphi) \zeta + B \nabla \varphi \cdot \nabla \zeta - \chi_\varphi \sigma \zeta \, dx,\\
\int_\Gamma K(\sigma_\infty - \sigma) \zeta \, d\mathcal{H}^{d-1} &= \int_\Omega D(\varphi)(\nabla \sigma - \eta \nabla \varphi) \cdot \nabla \zeta + \lambda_c \sigma h(\varphi) \zeta \, dx,
\end{aligned}
$$

where $\mathcal{H}^{d-1}$ is the $(d-1)$-dimensional Hausdorff measure on $\Gamma$. For $i = 1, 2$, $(\varphi_i, \mu_i, \sigma_i)$ denotes a weak solution with initial datum $\varphi_{0,i}$ and boundary datum $\sigma_{\infty,i}$ in place of $\varphi_0, \sigma_\infty$. The parameters are $K$, $\Omega$, $A$, $B$, $\lambda_p$, $\lambda_a$, $\lambda_c$, $\chi_\varphi$ and the Lipschitz constants of $h$ and $\Psi'$.

**Theorem.** (Quasi-static nutrient, item 2, Theorem 2.4.) If $d \le 4$, $h$ is Lipschitz, $m \equiv 1$ and $D$ is constant, then two weak solutions with $\varphi_i \in L^\infty(0,T; H^1) \cap H^1(0,T; (H^1)^*)$, $\mu_i \in L^2(0,T; H^1)$, $\sigma_i \in L^\infty(0,T; H^1)$, initial data $\varphi_{0,i} \in H^1$ and boundary data $\sigma_{\infty,i} \in L^\infty(0,T; L^2(\Gamma))$ satisfy

$$
\sup_{s \le T}\|\varphi_1 - \varphi_2\|_{L^2}^2 + \|\mu_1 - \mu_2\|_{L^2(L^2)}^2 + \|\nabla(\varphi_1 - \varphi_2)\|_{L^2(L^2)}^2 + \|\nabla(\sigma_1 - \sigma_2)\|_{L^2(L^2)}^2 + \|\sigma_1 - \sigma_2\|_{L^2(L^2(\Gamma))}^2 \le C\big(\|\varphi_{0,1} - \varphi_{0,2}\|_{L^2}^2 + \|\sigma_{\infty,1} - \sigma_{\infty,2}\|_{L^2(L^2(\Gamma))}^2\big),
$$

with $C$ depending on $\|\sigma_i\|_{L^\infty(H^1)}$, $T$ and the parameters.

## Depends on

None.

## Proof depends on

- [Gronwall inequality in integral form](../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Sources

- Harald Garcke and Kei Fong Lam, "Well-posedness of a Cahn--Hilliard system modelling tumour growth with chemotaxis and active transport", arXiv (2015), arXiv:1511.06143, Theorem 2.4, <https://doi.org/10.48550/arXiv.1511.06143>.
