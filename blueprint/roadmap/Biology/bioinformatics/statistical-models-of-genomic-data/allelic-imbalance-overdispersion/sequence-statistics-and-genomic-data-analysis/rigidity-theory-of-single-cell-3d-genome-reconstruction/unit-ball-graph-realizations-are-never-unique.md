# Unit ball graph realizations are never unique

This page asks whether binary Hi-C contact data can identify the 3D structure of a haploid genome in the contact-threshold model, where a contact is recorded exactly when two beads lie within a fixed distance of each other.

**Setting.** In a haploid cell each genomic locus (bead) $i \in V = \{1,\dots,n\}$ has one position $\rho(i) \in \mathbb R^d$ ($d = 3$ biologically). After rescaling, the fixed contact distance is $1$. A graph $G=(V,E)$ is a *$d$-dimensional unit ball graph* if it has a *unit ball realization*: a map $\rho : V \to \mathbb R^d$ with $\|\rho(i)-\rho(j)\| \le 1$ when $ij \in E$ and $\|\rho(i)-\rho(j)\| > 1$ when $ij \notin E$. Two realizations are the same *modulo isometries and scalings* when one is obtained from the other by a Euclidean isometry (translation, rotation or reflection) followed by multiplication by a positive constant. The data identify the structure when they determine $\rho$ uniquely up to these maps.

**Lemma.** If a contact is recorded exactly when two beads are within a fixed distance, the contact matrix is the adjacency matrix of a $d$-dimensional unit ball graph. Every such graph on at least three vertices has infinitely many unit ball realizations modulo isometries and scalings, so binary contact data alone never identify the structure.

## Expansion

The unit-ball non-uniqueness comes from perturbing, after a slight shrinking, any realization with all contact lengths strictly below threshold. This perturbation argument yields infinitely many classes only once there are at least three vertices. On one or two vertices there are only finitely many classes, so the vertex bound is needed.

## Sources

- Sean Dewar, Georg Grasegger, Kaie Kubjas, Fatemeh Mohammadi and Anthony Nixon, "Single-cell 3D genome reconstruction in the haploid setting using rigidity theory", arXiv:2407.10700 (2024), Lemma 3.4 (numbering of v1 and v2), <https://doi.org/10.48550/arXiv.2407.10700>.
