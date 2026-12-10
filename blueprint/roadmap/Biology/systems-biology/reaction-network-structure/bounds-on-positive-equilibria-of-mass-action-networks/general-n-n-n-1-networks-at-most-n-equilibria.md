# General (n,n,n-1) networks: at most n equilibria

This page concerns mass-action reaction networks with as many reactions as species and a stoichiometric subspace of codimension one. It asks how many positive nondegenerate equilibria such a network can have on one stoichiometric class, with no assumption on the molecularities of its reactions.

**Setting.** A reaction network with $n$ species and $m$ reactions $a_j \to b_j$ ($a_j, b_j \in \mathbb{Z}^n_{\ge 0}$) has stoichiometric matrix $\Gamma \in \mathbb{Z}^{n\times m}$ with columns $b_j-a_j$ and rank $r$; it is called an $(n,m,r)$ network. Under mass action with rate constants $\kappa \in \mathbb{R}^m_{>0}$ the dynamics are $\dot x = \Gamma\,(\kappa \circ x^{A})$, where $\circ$ is the componentwise product and $x^{A}$ is the vector of monomials $x^{a_j}$. Positive equilibria lie in stoichiometric classes $(x_0 + \operatorname{im}\Gamma)\cap\mathbb{R}^n_{>0}$; an equilibrium is *nondegenerate* if the Jacobian restricted to $\operatorname{im}\Gamma$ is nonsingular.

**Theorem.** Consider an $(n,n,n-1)$ mass-action network (as many reactions as species, stoichiometric subspace of codimension one). It admits at most $n$ positive nondegenerate equilibria on any stoichiometric class.

## Expansion

The general result behind this bound covers $(n,m,n-1)$ networks that are not overdetermined with respect to their finest flux-cone partition $\mathcal{P}_f$ (the finest partition of the reactions over which $\ker\Gamma$ factors; $p_f$ is its number of blocks) and satisfy $n\le m\le n+p_f-1$: such networks are toric (the positive equilibrium set has a monomial parameterisation $\mu\mapsto c(\kappa)\circ\mu^{\widehat Q}$, with $\mu>0$ and $\widehat Q$ an exponent column), so equilibria on a stoichiometric class solve $Z\big(c(\kappa)\circ\mu^{\widehat Q}\big)=K$ for a single conservation law $Z$ (a nonzero row vector with $Z\Gamma=0$) and total amount $K$. The normalised volume of the convex hull of the relevant exponent rows and the origin bounds the number of nondegenerate solutions by $n$.

## Sources

- M. Banaji, E. Feliu, "Positive equilibria in mass action networks: geometry and bounds", *Journal of Mathematical Biology* 93(3) (2026), 37, Theorem 4.16(i) and Corollary 4.17(i), <https://doi.org/10.1007/s00285-026-02429-8> (preprint arXiv:2409.06877).
