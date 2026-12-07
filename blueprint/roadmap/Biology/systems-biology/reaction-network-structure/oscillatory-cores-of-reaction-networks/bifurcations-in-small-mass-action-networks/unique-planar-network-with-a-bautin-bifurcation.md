# Unique planar network with a Bautin bifurcation

This page concerns planar, quadratic mass-action networks with at most four reactions and product molecularity at most three. It asks how many of these networks admit a Bautin bifurcation of a positive equilibrium.

**Setting.** A mass-action network with $n$ species and $m$ reactions has the ODE $\dot x = \Gamma\big(\kappa \circ x^{A}\big)$ on $\mathbb{R}^n_{>0}$. Here $\Gamma \in \mathbb{R}^{n \times m}$ is the stoichiometric matrix, and the columns of $A^\top$ (rows of $A \in \mathbb{R}^{m \times n}$) are the source complexes. The vector $x^A$ is the vector of monomials $x^{A_k} = \prod_{j=1}^{n} x_j^{A_{kj}}$, $\kappa \in \mathbb{R}^m_{>0}$ are rate constants, and $\circ$ is the componentwise product. The product complex of reaction $k$ is its source complex plus the $k$-th column of $\Gamma$. The molecularity of a complex is the sum of its stoichiometric coefficients. A Bautin bifurcation is the codimension-two bifurcation of an equilibrium with a pair of purely imaginary eigenvalues at which the first Lyapunov coefficient of the Andronov–Hopf bifurcation also vanishes.

**Theorem.** Among networks with two species, source complexes of molecularity at most two and product complexes of molecularity at most three, with at most four reactions, a unique such network admits a Bautin bifurcation.

## Expansion

The result comes from a computer-assisted enumeration of dynamically nonequivalent networks. For each bifurcation type, the enumeration checks the nondegeneracy and transversality conditions.

## Sources

- M. Banaji, B. Boros, J. Hofbauer, "Bifurcations in planar, quadratic mass-action networks with few reactions and low molecularity", Nonlinear Dynamics 112 (2024) 21425–21448, Section 1 and Remark 31 (c) (Section 4), <https://doi.org/10.1007/s11071-024-10068-1> (PMC11466909).
