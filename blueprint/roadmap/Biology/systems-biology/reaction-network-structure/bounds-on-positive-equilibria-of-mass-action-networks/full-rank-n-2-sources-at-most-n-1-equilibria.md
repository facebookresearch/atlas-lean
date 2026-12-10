# Full-rank, n+2 sources: at most n+1 equilibria

This page is about mass-action reaction networks whose stoichiometric matrix has full rank and whose reactions use exactly $n+2$ distinct reactant complexes. It asks how many positive nondegenerate equilibria such a network can have for a fixed choice of rate constants.

**Setting.** A reaction network with $n$ species and $m$ reactions $a_j \to b_j$ ($a_j, b_j \in \mathbb{Z}^n_{\ge 0}$) has stoichiometric matrix $\Gamma \in \mathbb{Z}^{n\times m}$ with columns $b_j-a_j$ and rank $r$; it is called an $(n,m,r)$ network. Under mass action with rate constants $\kappa \in \mathbb{R}^m_{>0}$ the dynamics are $\dot x = g_\kappa(x) := \Gamma\,(\kappa \circ x^{A})$, where $\circ$ is the componentwise product and $x^{A}$ is the vector of monomials $x^{a_j} = \prod_{i=1}^n x_i^{(a_j)_i}$. A *positive equilibrium* is a point $x \in \mathbb{R}^n_{>0}$ with $\Gamma\,(\kappa \circ x^{A}) = 0$. Positive equilibria lie in stoichiometric classes $(x_0 + \operatorname{im}\Gamma)\cap\mathbb{R}^n_{>0}$; an equilibrium is *nondegenerate* if the Jacobian matrix of $g_\kappa$ at it, restricted to $\operatorname{im}\Gamma$, is nonsingular. The *sources* are the distinct reactant complexes $a_j$. The network is *dynamically nontrivial* if its positive flux cone $\ker\Gamma\cap\mathbb{R}^m_{>0}$ is nonempty.

**Theorem.** Let the network be an $(n,m,n)$ network, i.e. $\Gamma$ has full rank $n$. If it is dynamically nontrivial and has $n+2$ distinct sources, then for every choice of rate constants it has at most $n+1$ positive nondegenerate equilibria.

## Expansion

Positive equilibria are solutions of $\kappa\circ x^A \in \ker\Gamma$. Writing a flux $v\in\ker\Gamma\cap\mathbb{R}^m_{>0}$ in coordinates on the flux cone and eliminating $x$ through the monomial relations among sources produces an alternative system, in one-to-one smooth correspondence with the positive equilibria, whose number of variables and monomials is controlled by the number of sources. With $n+2$ sources it is a "fewnomial" system with $k=1$, and the bound of $n+1$ positive nondegenerate solutions for such systems applies.

## Sources

- M. Banaji, E. Feliu, "Positive equilibria in mass action networks: geometry and bounds", *Journal of Mathematical Biology* 93(3) (2026), 37, Theorem 4.24, <https://doi.org/10.1007/s00285-026-02429-8> (preprint arXiv:2409.06877).
