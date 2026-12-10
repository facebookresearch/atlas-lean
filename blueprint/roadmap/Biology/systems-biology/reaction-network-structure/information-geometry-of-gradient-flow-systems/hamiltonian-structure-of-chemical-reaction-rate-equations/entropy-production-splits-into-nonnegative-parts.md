# Entropy production splits into nonnegative parts

This page concerns the thermodynamics of a chemical reaction network away from equilibrium. The network is described by its reaction rate equation and by a steady solution of the associated Hamilton–Jacobi equation. The page asks how the total entropy production rate along the reaction rate equation divides into parts, and what signs those parts have.

**Setting.** A reaction network with $N$ species and $M$ reversible reactions $j$ (stoichiometric change $\nu_j \in \mathbb{Z}^N$) in a container of volume $V$ is modeled by a random time-changed Poisson process for the concentrations $X^V(t) = (\text{molecule counts})/V$ with mesoscopic mass-action propensities. As $V \to \infty$ the law of large numbers gives the **reaction rate equation** (RRE)

$$\dot x = \sum_{j=1}^M \nu_j\big(\Phi^+_j(x) - \Phi^-_j(x)\big), \qquad \Phi^\pm_j(x) = k^\pm_j\prod_{\ell=1}^N x_\ell^{\nu^\pm_{j\ell}},$$

where $x_\ell$ is the concentration of species $\ell$, $\nu^+_{j\ell} \ge 0$ and $\nu^-_{j\ell} \ge 0$ are the stoichiometric coefficients of species $\ell$ on the left and on the right side of reaction $j$, $\nu_j = (\nu^-_{j\ell} - \nu^+_{j\ell})_{\ell=1}^N$, and $k^\pm_j \ge 0$ are the forward and backward rate constants. The WKB ansatz $p(x,t) \approx e^{-V\psi(x,t)}$ for the chemical master equation yields the Hamilton–Jacobi equation $\partial_t\psi + H(\nabla\psi, x) = 0$ with the convex Hamiltonian

$$H(p,x) = \sum_{j=1}^M\Big(\Phi^+_j(x)\big(e^{\nu_j\cdot p} - 1\big) + \Phi^-_j(x)\big(e^{-\nu_j\cdot p} - 1\big)\Big).$$

**Definitions.** $\psi^{ss}$ is a steady solution of the Hamilton–Jacobi equation, $H(\nabla\psi^{ss}(x), x) = 0$. Let $K(x) = \int_0^1 (1-\theta)\,\nabla^2_{pp}H(\theta\nabla\psi^{ss}(x), x)\,d\theta$, where $\nabla^2_{pp}H$ is the matrix of second derivatives of $H$ in $p$. Along a solution $x = x(t)$ of the RRE, $\Phi^\pm_j$ stands for $\Phi^\pm_j(x(t))$ and $\nabla\psi^{ss}$ stands for $\nabla\psi^{ss}(x(t))$. $\langle\cdot,\cdot\rangle$ is the Euclidean inner product on $\mathbb{R}^N$. $k_B$ is Boltzmann's constant, $T$ is the temperature, and $\dot S_{\mathrm{tot}}$ is the total entropy production rate. For positive numbers $a$ and $b$, the relative entropy is $\mathrm{KL}(a \,\|\, b) = a\ln(a/b) - a + b$.

**Proposition.** The total entropy production rate splits into non-adiabatic and adiabatic (housekeeping) parts, both nonnegative:

$$T\dot S_{\mathrm{tot}} = T\dot S_{\mathrm{na}} + T\dot S_{\mathrm{a}}, \qquad T\dot S_{\mathrm{na}} = k_BT\,\langle K(x)\nabla\psi^{ss}, \nabla\psi^{ss}\rangle, \qquad T\dot S_{\mathrm{a}} = k_BT\sum_j\Big[\mathrm{KL}\big(\Phi^+_j \,\|\, \Phi^-_je^{-\nu_j\cdot\nabla\psi^{ss}}\big) + \mathrm{KL}\big(\Phi^-_j \,\|\, \Phi^+_je^{\nu_j\cdot\nabla\psi^{ss}}\big)\Big].$$

## Expansion

For open systems coupled to chemostats, the adiabatic entropy production measures the energy needed to sustain the non-equilibrium circulation.

## Sources

- Yuan Gao and Jian-Guo Liu, "Revisit of macroscopic dynamics for some non-equilibrium chemical reactions from a Hamiltonian viewpoint", arXiv:2108.05396 (2021), Proposition 3.7, <https://doi.org/10.48550/arXiv.2108.05396>. Published version: J. Stat. Phys. 189 (2022) 22, <https://doi.org/10.1007/s10955-022-02985-5>.
