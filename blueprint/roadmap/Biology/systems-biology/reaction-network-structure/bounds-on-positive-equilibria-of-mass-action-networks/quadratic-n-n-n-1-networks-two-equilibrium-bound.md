# Quadratic (n,n,n-1) networks: two-equilibrium bound

This page concerns quadratic mass-action reaction networks with as many reactions as species and a stoichiometric subspace of codimension one. It asks how many positive nondegenerate equilibria such a network can have on one stoichiometric class, for which $n$ the bound is attained, and when it is smaller.

**Setting.** A reaction network with $n$ species and $m$ reactions $a_j \to b_j$ ($a_j, b_j \in \mathbb{Z}^n_{\ge 0}$) has stoichiometric matrix $\Gamma \in \mathbb{Z}^{n\times m}$ with columns $b_j-a_j$ and rank $r$; it is called an $(n,m,r)$ network. Under mass action with rate constants $\kappa \in \mathbb{R}^m_{>0}$ the dynamics are $\dot x = \Gamma\,(\kappa \circ x^{A})$, where $\circ$ is the componentwise product and $x^{A}$ is the vector of monomials $x^{a_j}$. Positive equilibria lie in stoichiometric classes $(x_0 + \operatorname{im}\Gamma)\cap\mathbb{R}^n_{>0}$; an equilibrium is *nondegenerate* if the Jacobian restricted to $\operatorname{im}\Gamma$ is nonsingular. The *sources* are the distinct reactant complexes $a_j$. Here $A$ is the $m\times n$ matrix whose rows are the sources, $\operatorname{im}A$ is its column space, $\mathbf{1}$ is the vector of length $m$ with all entries equal to one, and $\ker\Gamma^{\top}$ is the set of vectors $\omega\in\mathbb{R}^n$ with $\omega^{\top}\Gamma=0$ (the conservation laws).

**Theorem.** Consider an $(n,n,n-1)$ mass-action network (as many reactions as species, stoichiometric subspace of codimension one). If the network is quadratic (every source has total degree at most $2$), it admits at most two positive nondegenerate equilibria on each stoichiometric class, the smallest $n$ for which two are attained is $n=3$, and the bound drops to one if $\mathbf{1}\in\operatorname{im}A$ and there is a nonzero $\omega\in\ker\Gamma^{\top}\cap\mathbb{R}^n_{\ge 0}$.

## Expansion

The positive equilibrium set of such a network has a monomial parameterisation $\mu\mapsto c(\kappa)\circ\mu^{\widehat Q}$, with $\mu>0$ and $\widehat Q$ an exponent column. In the quadratic case the exponent matrix $\widehat Q$ can be chosen with entries in $\{-1,0,1,2\}$, which gives the sharper bounds.

## Sources

- M. Banaji, E. Feliu, "Positive equilibria in mass action networks: geometry and bounds", *Journal of Mathematical Biology* 93(3) (2026), 37, Corollary 5.13, <https://doi.org/10.1007/s00285-026-02429-8> (preprint arXiv:2409.06877).
