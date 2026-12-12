# Rohr–Saavedra–Bascompte structural stability theorem for mutualistic networks

This node covers the structural stability theorem of R. P. Rohr, S. Saavedra, and J. Bascompte (2014) for bipartite mutualistic ecological networks (such as plant–pollinator communities) governed by Lotka–Volterra dynamics $\dot{x} = \operatorname{diag}(x)(r - A x)$. Here $A$ is the interaction matrix combining intraguild competition and interguild mutualism. A community is *feasible* if the equilibrium $x^* = A^{-1} r$ satisfies $x^* > 0$, i.e., if the intrinsic growth-rate vector $r$ lies inside the positive simplicial cone $D_F(A) = \{A x : x \in \mathbb{R}_+^S\}$ spanned by the columns of $A$. Rohr, Saavedra, and Bascompte characterized the *structural stability* of coexistence via the solid angle (normalized spherical volume) $\Omega(A)$ of the feasibility cone $D_F(A) \cap S^{S-1}$ (expressible as a multivariate Gaussian orthant probability) and proved conditions under which increasing nestedness of the bipartite mutualistic adjacency matrix expands the feasibility domain $\Omega(A)$ and minimizes effective interspecific competition.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Definition of the feasibility domain $D_F(A) = \{A x : x > 0\}$ of a generalized Lotka–Volterra interaction matrix $A$ and its normalized spherical volume $\Omega(A)$.
2. Exact representation of $\Omega(A)$ as a positive-orthant Gaussian integral (Ribando / Gourion–Seeger formula) and global stability conditions when $A$ is Volterra–Lyapunov dissipative.
3. Structural stability comparison theorems for bipartite mutualistic matrices showing how nestedness and weak trade-offs enlarge $\Omega(A)$ and increase the distance from the structural vector $r$ to the boundary $\partial D_F(A)$.

## Sources

- R. P. Rohr, S. Saavedra, and J. Bascompte, "On the structural stability of mutualistic systems", *Science* 345 (2014), 1253497.
- S. Saavedra, R. P. Rohr, J. Bascompte, O. Godoy, N. J. B. Kraft, and J. M. Levine, "A structural approach for understanding multispecies coexistence", *Ecological Monographs* 87 (2017), 470–486.
