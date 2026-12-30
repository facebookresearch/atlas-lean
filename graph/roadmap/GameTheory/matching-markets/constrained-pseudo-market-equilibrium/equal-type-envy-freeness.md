# Equal-type envy-freeness

Fix a [constrained allocation problem and constraint system](pseudo-market-equilibrium.md) with finite agent and object sets $I$ and $O$, feasible set $C$, utilities $u_i$, consumption spaces $X_i$ and priced inequalities $\Omega^\ast$. For each such inequality $c$, let $a_i^c$ be its vector of coefficients on agent $i$'s bundle.

Agents $i,j\in I$ have equal type if $X_i=X_j$ and $a_i^c=a_j^c$ for every $c\in\Omega^\ast$. At an assignment $x$, agent $i$ envies $j$ if $u_i(x_j)>u_i(x_i)$, where $x_j$ is the bundle assigned to $j$.

An assignment is *equal-type envy-free* exactly when it belongs to $C$ and no agent envies any agent of equal type. With no agents the comparison is vacuous, but feasibility is still required.

## Sources

- Federico Echenique, Antonio Miralles and Jun Zhang, *Constrained pseudo-market equilibrium*, American Economic Review 111 (2021), 3699–3732, Section 2.6 (not read; unverified).
