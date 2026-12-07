# Martingale solutions of a stochastic tumor model

This page concerns a stochastic Cahn-Hilliard model of tumor growth with chemotaxis, variable mobilities and multiplicative noise. It asks whether the system has a probabilistically weak (martingale) solution under general growth conditions on the potential, and with which regularity and energy bound.

**Model.** In a bounded domain $D\subset\mathbb R^d$, $d\in\{2,3\}$, with smooth boundary, and on a time interval $[0,T]$ for a fixed final time $T>0$, let $\phi\in[0,1]$ be the tumor volume fraction (diffuse interface between tumor $\{\phi=1\}$ and healthy tissue $\{\phi=0\}$), $\sigma$ the nutrient concentration and $\mu$ the chemical potential. With a double-well potential $\Psi$, interface width $\varepsilon$, chemotaxis coefficient $\chi\ge0$, mobilities $m_1(\phi),m_2(\sigma)$, growth function $f$, proliferation $\beta\sigma f(\phi)$ (proliferation rate $\beta$), apoptosis $\alpha f(\phi)$ (apoptosis rate $\alpha$) and nutrient consumption $\delta\sigma f(\phi)$ (consumption rate $\delta$), the stochastic system is

$$d\phi=\operatorname{div}\big(m_1(\phi)(\nabla\mu-\chi\nabla\sigma)\big)dt+(\beta\sigma-\alpha)f(\phi)\,dt+G_1(\phi)\,dW_1,\qquad \mu=\Psi'(\phi)-\varepsilon^2\Delta\phi,$$

$$d\sigma=\operatorname{div}\big(m_2(\sigma)(\nabla\sigma-\chi\nabla\phi)\big)dt-\delta\sigma f(\phi)\,dt+G_2(\sigma)\,dW_2,$$

with independent cylindrical Wiener processes $W_1,W_2$ on separable Hilbert spaces $U_1,U_2$ (orthonormal bases $(u_k)$), noise operators $G_1,G_2$, homogeneous Neumann conditions $\partial_n\phi=\partial_n\mu=\partial_n\sigma=0$ on $\partial D$, and initial data $\phi(0)=\phi_0$, $\sigma(0)=\sigma_0$. Write $H=L^2(D)$, $V=H^1(D)$ and $V_2=\{v\in H^2(D):\partial_nv=0\}$. Here $C^{0,1}(\mathbb R;[0,1])$ is the set of Lipschitz functions with values in $[0,1]$, $W^{1,\infty}(\mathbb R)$ is the space of bounded Lipschitz functions, and $\mathcal L^2(U_i,H)$ is the space of Hilbert-Schmidt operators from $U_i$ to $H$.

**Martingale solution.** A martingale (probabilistically weak) solution consists of a filtered probability space $(\Omega,\mathcal F,(\mathcal F_t)_t,\mathbb P)$ satisfying the usual conditions, with expectation $\mathbb E$, cylindrical Wiener processes $W_1,W_2$ on $U_1,U_2$ defined on it, and progressively measurable processes $\phi,\mu,\sigma$ with, almost surely, $\phi\in C^0([0,T];H)\cap L^2(0,T;V_2)$, $\mu\in L^2(0,T;V)$ and $\sigma\in C^0([0,T];H)\cap L^2(0,T;V)$, such that $\mu=\Psi'(\phi)-\varepsilon^2\Delta\phi$ and both equations hold in variational form, tested with every $v\in V$, for every $t\in[0,T]$, almost surely. The probability space and the Wiener processes are part of the solution and are not fixed in advance. For a Banach space $X$ and $p\ge1$, $L^p(\Omega;X)$ is the space of $X$-valued random variables $Z$ with $\mathbb E\|Z\|_X^p<\infty$. In the energy inequality, $L^2(H)$ and $L^2(V)$ stand for $L^2(0,T;H)$ and $L^2(0,T;V)$, and $\sup_s$ is the supremum over $s\in[0,T]$.

**Theorem (existence of martingale solutions).** Assume

- (A1) $\alpha,\beta,\delta,\chi\ge0$ and $\varepsilon>0$ are fixed;
- (A2) $f\in C^{0,1}(\mathbb R;[0,1])$;
- (A3) $m_1,m_2\in C^0(\mathbb R;[m_0,m_\infty])$ with $0<m_0\le m_\infty<\infty$;
- (A4) $\Psi\in C^2(\mathbb R;\mathbb R_{\ge0})$, $\Psi'(0)=0$, and for some $C_\Psi>0$ and all $x$, $|\Psi'(x)|^q+|\Psi''(x)|\le C_\Psi(1+|\Psi(x)|)$ and $\Psi''(x)\ge-C_\Psi$, where $q>1$ if $\chi=0$ or $m_1$ is constant, and $q=2$ if $\chi>0$ and $m_1$ is non-constant;
- (A5) for $i\in\{1,2\}$, $G_i:H\to\mathcal L^2(U_i,H)$ is measurable and $G_i(v)u_k=g_{i,k}(v)$ for all $v\in H$, $k\in\mathbb N$, for functions $g_{i,k}\in W^{1,\infty}(\mathbb R)$ with $C_{G_i}:=\sum_k\|g_{i,k}\|^2_{W^{1,\infty}(\mathbb R)}<\infty$;
- (A6) $\phi_0\in V$ with $\Psi(\phi_0)\in L^1(D)$, and $\sigma_0\in H$.

Then there is a probabilistically weak (martingale) solution with $\phi\in L^\ell(\Omega;C^0([0,T];H))\cap L^{\ell/2}(\Omega;L^2(0,T;V_2))$, $\mu\in L^{\ell/2}(\Omega;L^2(0,T;V))$, $\sigma\in L^\ell(\Omega;C^0([0,T];H))\cap L^{\ell/2}(\Omega;L^2(0,T;V))$ for every $\ell\ge2$, satisfying the energy inequality

$$\mathbb E\sup_s\|\phi\|_V^2+\mathbb E\sup_s\|\Psi(\phi)\|_{L^1}+\mathbb E\|\nabla\mu\|_{L^2(H)}^2+\mathbb E\sup_s\|\sigma\|_H^2+\mathbb E\|\sigma\|^2_{L^2(V)}\le c\big(1+\|\phi_0\|_V^2+\|\Psi(\phi_0)\|_{L^1}+\|\sigma_0\|_H^2\big),$$

where the constant $c$ depends only on $D,T,\alpha,\beta,\delta,\chi,\varepsilon,C_\Psi,q,m_0,m_\infty,C_{G_1},C_{G_2}$.

## Expansion

This is the first such result for stochastic tumor models with non-constant mobilities. Monotone-operator theory does not apply because of the non-constant mobilities and the coupling between the Cahn-Hilliard and reaction-diffusion equations, so the proof uses a two-level approximation: a Galerkin projection in space and a Yosida-type regularization of $\Psi'$. Uniform energy estimates follow from Itô's formula for the Ginzburg-Landau energy plus the nutrient $L^2$ norm, with the chemotactic cross terms absorbed using the potential's growth, and with Burkholder-Davis-Gundy controlling the stochastic integrals. Tightness of the laws, Prokhorov and Skorokhod theorems, and identification of the limit martingale give a martingale solution.

The source's theorem displays the energy bound without the additive $1$. But its proof's estimates carry an additive constant (for example the term $KC_{G_2}|D|T$ from the nutrient noise), and this constant is needed: (A5) allows noise that does not vanish at zero, so a solution with zero initial data can have positive energy. The bound is therefore stated here with $1+$ on the right-hand side, as in the source's uniform estimates.

## Sources

- M. Fritz, L. Scarpa, "Analysis and computations of a stochastic Cahn-Hilliard model for tumor growth with chemotaxis and variable mobility", *Stochastics and Partial Differential Equations: Analysis and Computations* 13(2) (2025), 1051–1096, Section 3, theorem "Existence of martingale solutions", <https://doi.org/10.1007/s40072-025-00348-1> (preprint arXiv:2312.06288).
