# No cusp bifurcation in (n, n+2, n) networks

This page concerns mass-action networks with $n$ species, $n + 2$ reactions, no conservation laws and affinely spanning source complexes. It asks whether the rate constants of such a network can unfold a cusp bifurcation of an equilibrium.

**Setting.** A mass-action network with $n$ species and $m$ reactions has the ODE $\dot x = \Gamma\big(\kappa \circ x^{A}\big)$ on $\mathbb{R}^n_{>0}$. Here $\Gamma \in \mathbb{R}^{n \times m}$ is the stoichiometric matrix, and the columns of $A^\top$ (rows of $A \in \mathbb{R}^{m \times n}$) are the source complexes. The vector $x^A$ is the vector of monomials $x^{A_k}$, and $\kappa \in \mathbb{R}^m_{>0}$ are rate constants. The row $A_k$ is the $k$-th row of $A$, the monomial is $x^{A_k} = \prod_{j=1}^{n} x_j^{A_{kj}}$, and $\circ$ is the componentwise product of vectors. Call it an $(n, m, n)$ network if $\Gamma$ has rank $n$ (no conservation laws) and the matrix $[A \mid \mathbf{1}]$ has rank $n + 1$ (the source complexes affinely span $\mathbb{R}^n$). Here $\mathbf{1} \in \mathbb{R}^m$ is the column of ones. An $(n, n+2, n)$ network is an $(n, m, n)$ network with $m = n + 2$. A cusp bifurcation is the codimension-two bifurcation of an equilibrium with a simple zero eigenvalue at which the quadratic coefficient of the fold normal form also vanishes. A versal unfolding of a bifurcation is a parameter family through the bifurcating vector field from which every nearby family can be obtained, up to equivalence, by a change of parameters. A bifurcation is **unfolded by the rate constants** if the rate constants provide a versal unfolding of it.

**Theorem.** An $(n, n+2, n)$ mass-action network admits no cusp bifurcation unfolded by its rate constants.

## Expansion

In coordinates $y = \kappa^G \circ x$, monomial combinations of the rate constants are absorbed into the state variables and into a rescaling of time. So the network becomes a family of vector fields depending on only $m - 2$ parameters (Section 2.5). See [Codimension at most m − 2 in (n, m, n) networks](codimension-at-most-m-2-in-n-m-n-networks.md). For $m = n + 2$, the family takes the form $\gamma \circ f(y, \beta)$ with a positive componentwise scaling $\gamma \in \mathbb{R}^n_{>0}$ and one essential parameter $\beta \in \mathbb{R}$. [No cusp in scaled one-parameter families](no-cusp-in-scaled-one-parameter-families.md) shows, via the Jacobian and the quadratic Taylor terms, that such a family cannot unfold a cusp.

## Sources

- M. Banaji, B. Boros, J. Hofbauer, "Bifurcations in planar, quadratic mass-action networks with few reactions and low molecularity", Nonlinear Dynamics 112 (2024) 21425–21448, Theorem 36 (Section 6), <https://doi.org/10.1007/s11071-024-10068-1> (PMC11466909).
