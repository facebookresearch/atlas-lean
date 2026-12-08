# Regularity-structures local well-posedness for 3D $\Phi^4_3$ and 1D KPZ

Instantiating regularity structures, Gaussian model renormalization, and the abstract fixed-point theorem yields mollifier-independent local well-posedness for the 3D $\Phi^4_3$ equation (Hairer 2014) and for the 1D KPZ equation (Friz–Hairer 2020), with 1D KPZ matching the Cole–Hopf solution.

**Theorem (Regularity structures for $\Phi^4_3$ and 1D KPZ).**

1. *(3D $\Phi^4_3$, Hairer 2014.)* On $\mathbb{T}^3$ with parabolic scaling $\mathfrak{s} = (2, 1, 1, 1)$ and noise homogeneity $|\Xi| = -\frac{5}{2} - \kappa$ ($\kappa > 0$ small), the $\Phi^4_3$ regularity structure has negative-homogeneity trees including $\Psi, \Psi^2, \Psi^3, \mathcal{I}(\Psi^3)\Psi, \mathcal{I}(\Psi^3)\Psi^2, \mathcal{I}(\Psi^2)\Psi^2, \Psi^2 X_i$ (where $\Psi := \mathcal{I}(\Xi)$). With two diverging mass renormalization constants $c_1^\varepsilon \sim \varepsilon^{-1}$ and $c_2^\varepsilon \sim \log \varepsilon^{-1}$, the BPHZ-renormalized Gaussian models converge in probability as $\varepsilon \downarrow 0$ to a canonical limit model $\hat{Z}$, and the regularized solutions of $(\partial_t - \Delta)\phi_\varepsilon = -\phi_\varepsilon^3 + (3 c_1^\varepsilon - 9 c_2^\varepsilon)\phi_\varepsilon + \xi_\varepsilon$ converge in probability locally in time, for every initial condition $\phi_0 \in \mathcal{C}^\alpha(\mathbb{T}^3)$ with $\alpha \in (-\tfrac{2}{3}, -\tfrac{1}{2})$, to a unique mollifier-independent limit $\phi = \hat{\mathcal{R}} U$.
2. *(1D KPZ, Friz–Hairer 2020.)* On $\mathbb{T}^1$ with parabolic scaling $\mathfrak{s} = (2, 1)$ and $|\Xi| = -\frac{3}{2} - \kappa$, the KPZ regularity structure is locally subcritical; the BPHZ-renormalized Gaussian models converge as $\varepsilon \downarrow 0$, and the solutions of $(\partial_t - \partial_x^2) h_\varepsilon = (\partial_x h_\varepsilon)^2 - c_\varepsilon + \xi_\varepsilon$ converge locally in time, for every initial condition $h_0 \in \mathcal{C}^\beta(\mathbb{T}^1)$ with $\beta > 0$, to a universal limit $h = \hat{\mathcal{R}} U$ coinciding with the Cole–Hopf solution.

## Depends on

- [Gaussian model convergence and the BCCH renormalized SPDE theorem](bphz-convergence-and-renormalized-spde-equation.md)
- [Cole–Hopf solution of the 1D Kardar–Parisi–Zhang (KPZ) equation](../../stochastic-heat-equation-and-kpz/cole-hopf-solution-of-the-kpz-equation.md)

## Proof depends on

- [Gaussian model convergence and the BCCH renormalized SPDE theorem](bphz-convergence-and-renormalized-spde-equation.md)
- [Cole–Hopf solution of the 1D Kardar–Parisi–Zhang (KPZ) equation](../../stochastic-heat-equation-and-kpz/cole-hopf-solution-of-the-kpz-equation.md)

## Expansion

Decompose the regularity-structures instantiation for $\Phi^4_3$ and 1D KPZ into four milestones:
1. **$\Phi^4_3$ regularity structure and negative-homogeneity trees:** build the graded model space $T$ for $\mathcal{L} u = -u^3 + \xi$ on $\mathbb{T}^3$ with $|\Xi| = -5/2 - \kappa$ and enumerate all negative-homogeneity basis trees (Hairer 2014, Section 9.4).
2. **$\Phi^4_3$ Feynman-diagram Wiener chaos bounds:** verify the $L^2$ scaling estimates of Hairer Theorem 10.7 for every negative-homogeneity $\Phi^4_3$ tree after subtracting $c_1^\varepsilon$ and $c_2^\varepsilon$, proving $\hat{Z}^\varepsilon \to \hat{Z}$ (Hairer 2014, Section 10.5).
3. **1D KPZ regularity structure and renormalization cancellation:** construct the KPZ regularity structure, compute its BPHZ counterterms, and verify the algebraic cancellation of higher-order constants leaving only $c_\varepsilon$ (Friz–Hairer 2020, Chapter 15, Sections 15.1–15.4).
4. **Cole–Hopf identification for 1D KPZ:** verify that the reconstructed regularity-structures solution satisfies $e^h = u_{\mathrm{SHE}}$ via the regularized limit (Friz–Hairer 2020, Section 15.5).

## Sources

- M. Hairer, *A theory of regularity structures*, Invent. Math. 198 (2014), 269–504, Section 9.4 and Section 10.5, Theorem 1.15, [Springer](https://doi.org/10.1007/s00222-014-0505-4).
- P. K. Friz and M. Hairer, *A Course on Rough Paths: With an Introduction to Regularity Structures*, 2nd ed., Springer (2020), Chapter 15, Theorem 15.2, [Springer](https://doi.org/10.1007/978-3-030-41556-3). Locators are those of the authors' copy at https://www.hairersoft.com/hairer/notes/RoughPaths.pdf.
