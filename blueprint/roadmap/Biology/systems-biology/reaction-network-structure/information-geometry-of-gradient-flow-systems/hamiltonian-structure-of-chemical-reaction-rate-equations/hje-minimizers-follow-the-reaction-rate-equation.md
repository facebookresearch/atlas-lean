# HJE minimizers follow the reaction rate equation

This page concerns the Hamilton–Jacobi equation that the WKB expansion of the chemical master equation gives for a reaction network. It asks how the point where the time-dependent solution of this equation is smallest moves in time, and how that motion relates to the reaction rate equation (RRE) of the network.

**Setting.** A reaction network with $N$ species and $M$ reversible reactions $j$ (stoichiometric change $\nu_j \in \mathbb{Z}^N$) in a container of volume $V$ is modeled by a random time-changed Poisson process for the concentrations $X^V(t) = (\text{molecule counts})/V$ with mesoscopic mass-action propensities. As $V \to \infty$ the law of large numbers gives the **reaction rate equation** (RRE)

$$\dot x = \sum_{j=1}^M \nu_j\big(\Phi^+_j(x) - \Phi^-_j(x)\big), \qquad \Phi^\pm_j(x) = k^\pm_j\prod_{\ell=1}^N x_\ell^{\nu^\pm_{j\ell}},$$

where $x_\ell$ is the concentration of species $\ell$, $\nu^+_{j\ell} \ge 0$ and $\nu^-_{j\ell} \ge 0$ are the stoichiometric coefficients of species $\ell$ on the left and on the right side of reaction $j$, $\nu_j = (\nu^-_{j\ell} - \nu^+_{j\ell})_{\ell=1}^N$, and $k^\pm_j \ge 0$ are the forward and backward rate constants. The WKB ansatz $p(x,t) \approx e^{-V\psi(x,t)}$ for the chemical master equation, with $p(x,t)$ the probability of the rescaled state $x$ at time $t$, yields the Hamilton–Jacobi equation $\partial_t\psi + H(\nabla\psi, x) = 0$ with the convex Hamiltonian

$$H(p,x) = \sum_{j=1}^M\Big(\Phi^+_j(x)\big(e^{\nu_j\cdot p} - 1\big) + \Phi^-_j(x)\big(e^{-\nu_j\cdot p} - 1\big)\Big).$$

This $H$ is the chemical Hamiltonian. Then $H(0,x) = 0$, and the RRE is $\dot x = \nabla_pH(0,x)$, where $\nabla_pH$ is the vector $(\partial_{p_i}H)_{i=1}^N$.

**Definitions.** $\psi_0$ is the initial datum, $\psi(x,0) = \psi_0(x)$. In the source it is smooth and strictly convex, with minimum value $0$ and linear growth, $c_1|x| \le \psi_0(x) \le c_2|x|$ as $|x| \to \infty$ for positive constants $c_1, c_2$. The statement concerns the time interval $[0,T]$ on which the equation has a strictly convex classical solution. The dynamic solution $\psi(\cdot,t)$ is the solution of $\partial_t\psi + H(\nabla\psi, x) = 0$ with this initial datum. The minimizer of a function of $x$ is the point $\arg\min_x$ where it attains its minimum. The RRE solution started at $x_0$ is the solution of $\dot x = \nabla_pH(0,x)$ with $x(0) = x_0$.

**Proposition.** For the chemical Hamiltonian, the minimizer of the dynamic solution $\psi(\cdot,t)$ is the RRE solution started at the minimizer of $\psi_0$.

## Sources

- Yuan Gao and Jian-Guo Liu, "Revisit of macroscopic dynamics for some non-equilibrium chemical reactions from a Hamiltonian viewpoint", arXiv:2108.05396 (2021), Section 3.1, Proposition 3.1 (iii), <https://doi.org/10.48550/arXiv.2108.05396>. Published version: J. Stat. Phys. 189 (2022) 22, <https://doi.org/10.1007/s10955-022-02985-5>.
