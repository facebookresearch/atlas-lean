# Backbone powers are generically globally rigid

This page asks whether distances between beads that are close along the chromosome backbone suffice to identify the 3D structure of a haploid chromosome, using powers of the backbone path.

**Setting.** Each genomic locus (bead) $i \in V = \{1,\dots,n\}$ has one position $\rho(i) \in \mathbb R^d$ ($d = 3$ biologically). Backbone edges join consecutive beads, so the backbone is the path on $V$. The $k$-th *power* $G^k$ of a graph $G$ adds to $G$ an edge $uv$ for every non-adjacent pair $u, v$ at distance at most $k$ in $G$. A *framework* $(G,\rho)$ is *globally rigid* if the edge lengths determine $\rho$ uniquely up to isometry. A framework (and its set of beads) is *generic* if the $d|V|$ coordinates of $\rho$ are algebraically independent over $\mathbb Q$. A graph is *generically globally $d$-rigid* if some (equivalently every) generic framework in $\mathbb R^d$ is globally rigid.

**Lemma.** If $G$ is a path (the chromosome backbone), then its $(d+1)$-th power $G^{d+1}$, joining all beads within $d+1$ steps along the backbone, is generically globally $d$-rigid; so distances between all beads at most $d+1$ apart along the chain identify the 3D structure when $d = 3$ and the beads are generic.

## Expansion

The backbone-power lemma follows by induction: $K_{d+2}$ is globally $d$-rigid and $G^{d+1}$ is built from it by adding vertices of degree $d+1$, an operation that preserves global rigidity whenever the $d+1$ neighbours affinely span $\mathbb R^d$ (true generically).

## Sources

- Sean Dewar, Georg Grasegger, Kaie Kubjas, Fatemeh Mohammadi and Anthony Nixon, "Single-cell 3D genome reconstruction in the haploid setting using rigidity theory", arXiv:2407.10700 (2024), Lemma 4.6 (numbering of v1 and v2), <https://doi.org/10.48550/arXiv.2407.10700>.
