# Bounded expansion via shallow topological minors

For an integer $s\ge 0$, a graph $H$ is a **shallow topological minor at depth $s$** of a finite simple graph $G$ if some subdivision of $H$ is a subgraph of $G$. Each edge must be replaced by a path of length between $1$ and $s+1$, with all internal vertices new and distinct across paths. The paths may have different lengths; the subgraph need not be induced.

Write $\widetilde\nabla_s(G)$ for the maximum average degree $2|E(H)|/|V(H)|$ of such nonempty graphs $H$ (take zero if $G$ is empty). A class $\mathcal C$ has **bounded expansion** if for every integer $s\ge 1$ there is a finite $D_s$ such that $\widetilde\nabla_s(G)\le D_s$ for every $G\in\mathcal C$. In particular this bounds ordinary subgraph density: a subgraph already has a model with all paths of length one.

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023; full version arXiv:2302.00352v3, §3.2, Definition 3.1 and the preceding definition of $\widetilde\nabla_s$.
