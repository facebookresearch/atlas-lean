# K_{1,13} is a minimal forbidden 3D unit ball graph

This page concerns which star graphs can arise as contact graphs in the three-dimensional contact-threshold model of single-cell Hi-C data, where two beads are in contact exactly when they lie within a fixed distance of each other.

**Setting.** Each bead $i \in V$ has a position $\rho(i) \in \mathbb R^d$, and the contact distance is rescaled to $1$. A graph $G=(V,E)$ is a *$d$-dimensional unit ball graph* if there is a map $\rho : V \to \mathbb R^d$ with $\|\rho(i)-\rho(j)\| \le 1$ when $ij \in E$ and $\|\rho(i)-\rho(j)\| > 1$ when $ij \notin E$. The star $K_{1,m}$ has one centre vertex joined to $m$ leaves and no other edges. A graph is a *minimal forbidden subgraph* of unit ball graphs if it is not a unit ball graph but every proper induced subgraph of it is one. The *kissing number* in $\mathbb R^3$ is the largest number of unit balls with disjoint interiors that can all touch one central unit ball.

**Lemma.** For $d=3$, $K_{1,13}$ is a minimal forbidden subgraph of unit ball graphs (kissing number $12$).

## Sources

- Sean Dewar, Georg Grasegger, Kaie Kubjas, Fatemeh Mohammadi and Anthony Nixon, "Single-cell 3D genome reconstruction in the haploid setting using rigidity theory", arXiv:2407.10700 (2024), Lemma 3.3 (numbering of v1 and v2), <https://doi.org/10.48550/arXiv.2407.10700>.
