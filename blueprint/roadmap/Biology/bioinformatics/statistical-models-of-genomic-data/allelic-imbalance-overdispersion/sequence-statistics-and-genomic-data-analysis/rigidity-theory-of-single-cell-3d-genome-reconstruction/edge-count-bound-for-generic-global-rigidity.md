# Edge count bound for generic global rigidity

This page gives a counting condition for haploid 3D genome reconstruction from measured distances: how many distance measurements a graph on the beads must carry before its generic frameworks can be determined uniquely up to isometry.

**Setting.** Each genomic locus (bead) $i \in V = \{1,\dots,n\}$ has one position $\rho(i) \in \mathbb R^d$, and the pairs with measured distances form the edges of a graph $G=(V,E)$. $|V|$ and $|E|$ are the numbers of vertices and edges, and $\binom{d+1}{2} = d(d+1)/2$. A *framework* $(G,\rho)$ is *globally rigid* if the edge lengths determine $\rho$ uniquely up to isometry. A framework is *generic* if the $d|V|$ coordinates of $\rho$ are algebraically independent over $\mathbb Q$. A graph is *generically globally $d$-rigid* if some (equivalently every) generic framework $(G,\rho)$ in $\mathbb R^d$ is globally rigid.

**Lemma.** Let $G=(V,E)$ be a graph on at least $d+2$ vertices. For $G$ to be generically globally $d$-rigid, a necessary condition is $|E| \ge d|V| - \binom{d+1}{2} + 1$.

## Sources

- Sean Dewar, Georg Grasegger, Kaie Kubjas, Fatemeh Mohammadi and Anthony Nixon, "Single-cell 3D genome reconstruction in the haploid setting using rigidity theory", arXiv:2407.10700 (2024), Lemma 4.4 (numbering of v1 and v2), <https://doi.org/10.48550/arXiv.2407.10700>.
