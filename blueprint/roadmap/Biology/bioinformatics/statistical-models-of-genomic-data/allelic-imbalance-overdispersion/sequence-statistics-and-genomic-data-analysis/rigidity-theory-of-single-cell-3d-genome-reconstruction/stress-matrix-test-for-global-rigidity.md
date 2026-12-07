# Stress-matrix test for global rigidity

This page answers when a graph of measured distances between beads determines a generic configuration of a haploid genome uniquely up to isometry, in terms of the equilibrium stresses of its frameworks.

**Setting.** Each genomic locus (bead) $i \in V = \{1,\dots,n\}$ has one position $\rho(i) \in \mathbb R^d$, and the pairs with measured distances form the edges of a graph $G=(V,E)$. A *framework* $(G,\rho)$ is *globally rigid* if the edge lengths determine $\rho$ uniquely up to isometry. A framework is *generic* if the $d|V|$ coordinates of $\rho$ are algebraically independent over $\mathbb Q$. A graph is *generically globally $d$-rigid* if some (equivalently every) generic framework in $\mathbb R^d$ is globally rigid. An *equilibrium stress* of $(G,\rho)$ is an assignment $\omega : E \to \mathbb R$ with $\sum_{j : ij \in E} \omega_{ij}(\rho(i)-\rho(j)) = 0$ for every $i \in V$. Its *stress matrix* $\Omega$ is the symmetric $|V| \times |V|$ matrix with $\Omega_{ij} = -\omega_{ij}$ for $ij \in E$, $\Omega_{ij} = 0$ for distinct non-adjacent $i, j$, and $\Omega_{ii} = \sum_{j : ij \in E} \omega_{ij}$.

**Theorem.** A graph on at least $d+2$ vertices is generically globally $d$-rigid iff some (equivalently every) generic framework has an equilibrium stress whose stress matrix $\Omega$ has rank $|V| - d - 1$ (Connelly; Gortler–Healy–Thurston).

## Sources

- Sean Dewar, Georg Grasegger, Kaie Kubjas, Fatemeh Mohammadi and Anthony Nixon, "Single-cell 3D genome reconstruction in the haploid setting using rigidity theory", arXiv:2407.10700 (2024), Theorem 4.5 (numbering of v1 and v2), <https://doi.org/10.48550/arXiv.2407.10700>.
