# Codimension at most m − 2 in (n, m, n) networks

This page concerns mass-action networks without conservation laws whose source complexes affinely span the state space. It asks how large the codimension of a bifurcation of positive equilibria can be when the network's rate constants are the only unfolding parameters.

**Setting.** A mass-action network with $n$ species and $m$ reactions has the ODE $\dot x = \Gamma\big(\kappa \circ x^{A}\big)$ on $\mathbb{R}^n_{>0}$. Here $\Gamma \in \mathbb{R}^{n \times m}$ is the stoichiometric matrix, and the columns of $A^\top$ (rows of $A \in \mathbb{R}^{m \times n}$) are the source complexes. The vector $x^A$ is the vector of monomials $x^{A_k}$, and $\kappa \in \mathbb{R}^m_{>0}$ are rate constants. The row $A_k$ is the $k$-th row of $A$, the monomial is $x^{A_k} = \prod_{j=1}^{n} x_j^{A_{kj}}$, and $\circ$ is the componentwise product of vectors. Call it an $(n, m, n)$ network if $\Gamma$ has rank $n$ (no conservation laws) and the matrix $[A \mid \mathbf{1}]$ has rank $n + 1$ (the source complexes affinely span $\mathbb{R}^n$). Here $\mathbf{1} \in \mathbb{R}^m$ is the column of ones. Positive equilibria are equilibria in $\mathbb{R}^n_{>0}$. The codimension of a bifurcation is the number of independent equality conditions that define it. A versal unfolding of a bifurcation is a parameter family through the bifurcating vector field from which every nearby family can be obtained, up to equivalence, by a change of parameters. A bifurcation is **unfolded by the rate constants** if the rate constants provide a versal unfolding of it.

**Theorem.** An $(n, m, n)$ mass-action network admits no bifurcation of positive equilibria of codimension greater than $m - 2$ unfolded by its rate constants.

## Expansion

Choose $U \in \mathbb{R}^{m \times (m-n-1)}$ so that $[A \mid \mathbf{1} \mid U]$ is invertible, and split its inverse into an $n \times m$ block $G$, a row $v$ and a block $W$, so that $I - AG = \mathbf{1} v + UW$. Use the coordinates $y = \kappa^G \circ x$, where $(\kappa^G)_i = \prod_{k=1}^{m} \kappa_k^{G_{ik}}$. In these coordinates, monomial combinations of the rate constants are absorbed into the state variables and into a rescaling of time. So the network becomes a family of vector fields depending on only $m - 2$ parameters (Section 2.5). A bifurcation of codimension $c$ needs $c$ independent unfolding parameters, giving the theorem.

## Sources

- M. Banaji, B. Boros, J. Hofbauer, "Bifurcations in planar, quadratic mass-action networks with few reactions and low molecularity", Nonlinear Dynamics 112 (2024) 21425–21448, Theorem 35 (Section 6), <https://doi.org/10.1007/s11071-024-10068-1> (PMC11466909).
