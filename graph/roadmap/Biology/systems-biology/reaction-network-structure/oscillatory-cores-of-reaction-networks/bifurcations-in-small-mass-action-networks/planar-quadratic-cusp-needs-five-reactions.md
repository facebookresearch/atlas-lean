# Planar quadratic cusp needs five reactions

This page concerns mass-action networks with two species and source complexes of molecularity at most two. It asks how many reactions such a network needs before a cusp bifurcation of an equilibrium can occur.

**Setting.** A mass-action network with $n$ species and $m$ reactions has the ODE $\dot x = \Gamma\big(\kappa \circ x^{A}\big)$ on $\mathbb{R}^n_{>0}$. Here $\Gamma \in \mathbb{R}^{n \times m}$ is the stoichiometric matrix, and the columns of $A^\top$ (rows of $A \in \mathbb{R}^{m \times n}$) are the source complexes. The vector $x^A$ is the vector of monomials $x^{A_k} = \prod_{j=1}^{n} x_j^{A_{kj}}$, $\kappa \in \mathbb{R}^m_{>0}$ are rate constants, and $\circ$ is the componentwise product. The molecularity of a complex is the sum of its stoichiometric coefficients. A planar quadratic network is a network with two species whose source complexes have molecularity at most two. A cusp bifurcation is the codimension-two bifurcation of an equilibrium with a simple zero eigenvalue at which the quadratic coefficient of the fold normal form also vanishes.

**Theorem.** Among mass-action networks, a cusp bifurcation in a planar quadratic network requires at least five reactions.

## Sources

- M. Banaji, B. Boros, J. Hofbauer, "Bifurcations in planar, quadratic mass-action networks with few reactions and low molecularity", Nonlinear Dynamics 112 (2024) 21425–21448, Section 1 (stated as a consequence of Theorem 36), Theorem 36, <https://doi.org/10.1007/s11071-024-10068-1> (PMC11466909).
