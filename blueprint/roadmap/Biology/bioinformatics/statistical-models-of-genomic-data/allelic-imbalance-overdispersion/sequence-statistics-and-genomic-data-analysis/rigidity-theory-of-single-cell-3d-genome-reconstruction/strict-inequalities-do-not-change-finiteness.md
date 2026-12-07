# Strict inequalities do not change finiteness

This page asks whether adding strict distance inequalities, such as those that Hi-C contacts and non-contacts give, to known distances between some pairs of beads can change whether a haploid 3D genome structure has finitely many reconstructions.

**Setting.** Each genomic locus (bead) $i \in V = \{1,\dots,n\}$ has one position $\rho(i) \in \mathbb R^d$. The data are distance equalities $\|\rho(i)-\rho(j)\| = \lambda_{ij}$ on some pairs $ij$, which form the edges of a graph $G=(V,E)$, and distance inequalities $\|\rho(i)-\rho(j)\| < r$ or $\|\rho(i)-\rho(j)\| > r$ on other pairs. A point set is *generic* if its $d n$ coordinates are algebraically independent over $\mathbb Q$. The *solution set* is the set of point sets in $\mathbb R^d$ that satisfy the same constraints, counted modulo isometries. A *framework* $(G,\rho)$ is *rigid* if, up to isometries, there are only finitely many realizations with the same edge lengths nearby.

**Proposition.** For a generic point set satisfying given distance equalities on some pairs and *strict* distance inequalities on others, finiteness of the solution set (modulo isometries) with and without the inequalities coincides: strict inequalities never restore rigidity lost by too few distance equations.

## Sources

- Sean Dewar, Georg Grasegger, Kaie Kubjas, Fatemeh Mohammadi and Anthony Nixon, "Single-cell 3D genome reconstruction in the haploid setting using rigidity theory", arXiv:2407.10700 (2024), Proposition 4.2 (numbering of v1 and v2), <https://doi.org/10.48550/arXiv.2407.10700>.
