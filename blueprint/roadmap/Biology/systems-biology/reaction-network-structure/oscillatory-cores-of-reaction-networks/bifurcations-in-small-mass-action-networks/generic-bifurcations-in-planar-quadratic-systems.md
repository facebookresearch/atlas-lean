# Generic bifurcations in planar quadratic systems

This page concerns planar, quadratic mass-action networks with at most four reactions and product molecularity at most three. It asks which generic bifurcations of positive equilibria occur in this class.

**Setting.** A mass-action network with $n$ species and $m$ reactions has the ODE $\dot x = \Gamma\big(\kappa \circ x^{A}\big)$ on $\mathbb{R}^n_{>0}$. Here $\Gamma \in \mathbb{R}^{n \times m}$ is the stoichiometric matrix, and the columns of $A^\top$ (rows of $A \in \mathbb{R}^{m \times n}$) are the source complexes. The vector $x^A$ is the vector of monomials $x^{A_k} = \prod_{j=1}^{n} x_j^{A_{kj}}$, $\kappa \in \mathbb{R}^m_{>0}$ are rate constants, and $\circ$ is the componentwise product. The product complex of reaction $k$ is its source complex plus the $k$-th column of $\Gamma$. The molecularity of a complex is the sum of its stoichiometric coefficients. Positive equilibria are equilibria in $\mathbb{R}^n_{>0}$. A bifurcation of a given type is generic when its nondegeneracy and transversality conditions hold. The fold bifurcation has one zero eigenvalue. The Andronov–Hopf bifurcation has a pair of purely imaginary eigenvalues. The Bogdanov–Takens bifurcation has a double zero eigenvalue. The Bautin bifurcation is an Andronov–Hopf bifurcation whose first Lyapunov coefficient also vanishes.

**Theorem.** For networks with two species, source complexes of molecularity at most two and product complexes of molecularity at most three, with at most four reactions, the generic bifurcations of positive equilibria that occur are exactly fold, Andronov–Hopf, Bogdanov–Takens and Bautin.

## Expansion

The classification is a computer-assisted enumeration of dynamically nonequivalent networks. For each bifurcation type, the enumeration checks the nondegeneracy and transversality conditions. Rank-one quadratic networks reduce to a one-dimensional quadratic ODE on each stoichiometric class, so they can only fold.

## Sources

- M. Banaji, B. Boros, J. Hofbauer, "Bifurcations in planar, quadratic mass-action networks with few reactions and low molecularity", Nonlinear Dynamics 112 (2024) 21425–21448, Sections 6 and 7 (also the abstract and Section 1), <https://doi.org/10.1007/s11071-024-10068-1> (PMC11466909).
