# Cahn-Hilliard tumour model: continuous dependence

This page concerns a Cahn-Hilliard-nutrient model of tumour growth with chemotaxis and active transport. It asks how weak solutions depend on the initial data and on the nutrient supply at the boundary, and whether weak solutions are unique.

**Model.** Let $\Omega \subset \mathbb{R}^d$ be a bounded Lipschitz domain with boundary $\Gamma$ and outer normal $\nu$, and let $T > 0$. The order parameter $\varphi$ ($\varphi = 1$ tumour, $\varphi = -1$ healthy tissue), chemical potential $\mu$ and nutrient concentration $\sigma$ satisfy

$$
\begin{aligned}
\partial_t \varphi &= \operatorname{div}\big(m(\varphi) \nabla \mu\big) + (\lambda_p \sigma - \lambda_a)\, h(\varphi),\\
\mu &= A\, \Psi'(\varphi) - B\, \Delta \varphi - \chi_\varphi\, \sigma,\\
\partial_t \sigma &= \operatorname{div}\big(n(\varphi)(\chi_\sigma \nabla \sigma - \chi_\varphi \nabla \varphi)\big) - \lambda_c\, \sigma\, h(\varphi),
\end{aligned}
$$

in $\Omega \times (0, T)$, with $\nabla\varphi \cdot \nu = \nabla \mu \cdot \nu = 0$ and the Robin nutrient supply $n(\varphi)\chi_\sigma \nabla \sigma \cdot \nu = K(\sigma_\infty - \sigma)$ on $\Gamma$, and initial data $\varphi(0) = \varphi_0$, $\sigma(0) = \sigma_0$. Here $\lambda_p$ (proliferation), $\lambda_a$ (apoptosis), $\lambda_c$ (consumption), $\chi_\varphi$ (chemotaxis and active transport) are non-negative, and $\chi_\sigma, A, B, K > 0$. The functions $m$ and $n$ are mobilities, $h$ is an interpolation function, $\Psi$ is a potential and $\sigma_\infty$ is the nutrient supply on $\Gamma$. The potential satisfies $\Psi \in C^{1,1}(\mathbb{R})$, and $0 \le h \le h_\infty$ for a positive constant $h_\infty$.

**Notation.** $H^1 = H^1(\Omega)$, $L^2 = L^2(\Omega)$, $(H^1)^*$ is the dual space of $H^1$ with duality pairing $\langle \cdot, \cdot \rangle$, and $L^p(0,T;X)$, $H^1(0,T;X)$ are the Bochner spaces of functions of time with values in a space $X$. $\|\cdot\|_{L^2(L^2)}$ is the norm of $L^2(0,T;L^2(\Omega))$, $\|\cdot\|_{L^2(L^2(\Gamma))}$ the norm of $L^2(0,T;L^2(\Gamma))$, and $\|\cdot\|_{L^\infty(L^2)}$ the norm of $L^\infty(0,T;L^2(\Omega))$. A weak solution is a triple $(\varphi, \mu, \sigma)$ with

$$
\varphi \in L^\infty(0,T; H^1) \cap H^1(0,T; (H^1)^*), \quad \mu \in L^2(0,T; H^1), \quad \sigma \in L^2(0,T; H^1) \cap L^\infty(0,T; L^2) \cap H^1(0,T; (H^1)^*),
$$

$\varphi(0) = \varphi_0$ and $\sigma(0) = \sigma_0$, such that for a.e. $t \in (0,T)$ and all $\zeta \in H^1$

$$
\begin{aligned}
\langle \partial_t \varphi, \zeta \rangle &= \int_\Omega -m(\varphi) \nabla \mu \cdot \nabla \zeta + (\lambda_p \sigma - \lambda_a) h(\varphi) \zeta \, dx,\\
\int_\Omega \mu \zeta \, dx &= \int_\Omega A \Psi'(\varphi) \zeta + B \nabla \varphi \cdot \nabla \zeta - \chi_\varphi \sigma \zeta \, dx,\\
\langle \partial_t \sigma, \zeta \rangle &= \int_\Omega -n(\varphi)(\chi_\sigma \nabla \sigma - \chi_\varphi \nabla \varphi) \cdot \nabla \zeta - \lambda_c \sigma h(\varphi) \zeta \, dx + \int_\Gamma K(\sigma_\infty - \sigma) \zeta \, d\mathcal{H}^{d-1},
\end{aligned}
$$

where $\mathcal{H}^{d-1}$ is the $(d-1)$-dimensional Hausdorff measure on $\Gamma$. For $i = 1, 2$, $(\varphi_i, \mu_i, \sigma_i)$ denotes a weak solution with initial data $\varphi_{0,i} \in H^1$, $\sigma_{0,i} \in L^2$ and boundary data $\sigma_{\infty,i} \in L^2(0,T; L^2(\Gamma))$ in place of $\varphi_0, \sigma_0, \sigma_\infty$. The parameters are $\lambda_p, \lambda_a, \lambda_c, \chi_\varphi, \chi_\sigma, A, B, K, h_\infty$, $\Omega$, $d$ and the Lipschitz constants of $h$ and $\Psi'$.

**Theorem.** (Continuous dependence and uniqueness.) If $d \le 4$, $h$ is Lipschitz and $m \equiv n \equiv 1$, then two weak solutions with data $(\varphi_{0,i}, \sigma_{0,i}, \sigma_{\infty,i})$ satisfy

$$
\sup_{s \le T}\big(\|\sigma_1 - \sigma_2\|_{L^2}^2 + \|\varphi_1 - \varphi_2\|_{L^2}^2\big) + \|\mu_1 - \mu_2\|_{L^2(L^2)}^2 + \|\nabla(\sigma_1 - \sigma_2)\|_{L^2(L^2)}^2 + \|\nabla(\varphi_1 - \varphi_2)\|_{L^2(L^2)}^2 \le C\big(\|\sigma_{0,1} - \sigma_{0,2}\|_{L^2}^2 + \|\varphi_{0,1} - \varphi_{0,2}\|_{L^2}^2 + \|\sigma_{\infty,1} - \sigma_{\infty,2}\|_{L^2(L^2(\Gamma))}^2\big),
$$

with $C$ depending on $\|\sigma_i\|_{L^\infty(L^2)}$, $T$ and the parameters; in particular weak solutions are unique.

## Expansion

For continuous dependence, the differences are tested against the inverse Neumann Laplacian of $\varphi_1 - \varphi_2$, and the restriction $d \le 4$ comes from the embedding $H^1 \subset L^4$ used to bound the products of differences.

## Depends on

None.

## Proof depends on

- [Gronwall inequality in integral form](../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Sources

- Harald Garcke and Kei Fong Lam, "Well-posedness of a Cahn--Hilliard system modelling tumour growth with chemotaxis and active transport", arXiv (2015), arXiv:1511.06143, Theorem 2.2, <https://doi.org/10.48550/arXiv.1511.06143>.
