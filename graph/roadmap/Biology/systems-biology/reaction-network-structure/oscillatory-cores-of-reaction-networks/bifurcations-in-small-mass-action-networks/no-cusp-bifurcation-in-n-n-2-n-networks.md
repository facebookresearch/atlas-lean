# No cusp bifurcation in (n, n+2, n) networks

This page concerns mass-action networks with $n$ species, $n + 2$ reactions, no conservation laws and affinely spanning source complexes. It asks whether the rate constants of such a network can unfold a cusp bifurcation of an equilibrium.

**Setting.** A mass-action network with $n$ species and $m$ reactions has the ODE $\dot x = \Gamma\big(\kappa \circ x^{A}\big)$ on $\mathbb{R}^n_{>0}$. Here $\Gamma \in \mathbb{R}^{n \times m}$ is the stoichiometric matrix, and the columns of $A^\top$ (rows of $A \in \mathbb{R}^{m \times n}$) are the source complexes. The vector $x^A$ is the vector of monomials $x^{A_k}$, and $\kappa \in \mathbb{R}^m_{>0}$ are rate constants. The row $A_k$ is the $k$-th row of $A$, the monomial is $x^{A_k} = \prod_{j=1}^{n} x_j^{A_{kj}}$, and $\circ$ is the componentwise product of vectors. Call it an $(n, m, n)$ network if $\Gamma$ has rank $n$ (no conservation laws). Here $\mathbf{1} \in \mathbb{R}^m$ is the column of ones. An $(n, n+2, n)$ network is an $(n, m, n)$ network with $m = n + 2$. A cusp bifurcation is the codimension-two bifurcation of an equilibrium with a simple zero eigenvalue at which the quadratic coefficient of the fold normal form also vanishes. A versal unfolding of a bifurcation is a parameter family through the bifurcating vector field from which every nearby family can be obtained, up to equivalence, by a change of parameters. A bifurcation is **unfolded by the rate constants** if the rate constants provide a versal unfolding of it.

**Theorem.** An $(n, n+2, n)$ mass-action network admits no cusp bifurcation unfolded by its rate constants.

## Sources

- M. Banaji, B. Boros, J. Hofbauer, "Bifurcations in planar, quadratic mass-action networks with few reactions and low molecularity", Nonlinear Dynamics 112 (2024) 21425–21448, Section 2.1 (definitions), Theorem 36 (Section 6), <https://doi.org/10.1007/s11071-024-10068-1> (PMC11466909).
