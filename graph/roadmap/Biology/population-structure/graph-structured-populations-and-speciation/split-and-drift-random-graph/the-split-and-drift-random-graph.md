# The split-and-drift random graph

This page defines the split-and-drift random graph, a random graph proposed as a null model for speciation. Its vertices are populations, its edges record which populations can still interbreed, and it comes from a dynamics of population splits and of divergence by drift.

**Model.** As a null model for speciation, the vertices $V = \{1,\dots,n\}$ are populations and edges mean that two populations can still interbreed. The graph evolves by

- **vertex duplication (split):** each vertex $i$ duplicates at rate $1$, choosing another vertex $j$ uniformly and replacing it by a copy of itself: $j$ loses its edges and is linked to $i$ and to all neighbors of $i$;
- **edge removal (drift):** each edge disappears at rate $\rho$.

The rate $\rho = \rho_n$ may depend on the number $n$ of vertices.

**Definition.** This irreducible Markov chain on graphs has a unique stationary law; the **split-and-drift random graph** $G_{n,r_n}$ is a sample from it, parametrized by $r_n = \frac{n-1}{2}\rho_n$.

## Depends on

None.

## Proof depends on

None.

## Sources

- François Bienvenu, Florence Débarre and Amaury Lambert, "The split-and-drift random graph, a null model for speciation", *Stochastic Process. Appl.* 129(6) (2019), 2010–2048. <https://doi.org/10.1016/j.spa.2018.06.009>
- Preprint version (the locators in this item follow its numbering): François Bienvenu, Florence Débarre and Amaury Lambert, "The split-and-drift random graph, a null model for speciation", arXiv:1706.01015 (2017), Sections 1.1–1.2 (formal description of the model and notation), Section 1.3 ($r_n$), <https://doi.org/10.48550/arXiv.1706.01015>.
