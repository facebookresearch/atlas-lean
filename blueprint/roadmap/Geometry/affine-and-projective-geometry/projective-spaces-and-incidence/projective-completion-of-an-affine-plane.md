# Projective completion of an affine plane

Adjoining one point at infinity for each parallel class of lines of an affine plane, together with the line at infinity, produces a synthetic projective plane. Conversely, deleting any line and all of its points from a projective plane yields an affine plane.

Let $(\mathcal{A}, \mathcal{L}_\mathcal{A})$ be an **affine plane**: two distinct points lie on a unique line, for every line $\ell$ and point $P \notin \ell$ there is a unique line through $P$ disjoint from $\ell$ (parallel to $\ell$), and there exist three non-collinear points. Two lines are parallel if they are equal or disjoint. This is an equivalence relation on $\mathcal{L}_\mathcal{A}$. Define $\mathcal{P} = \mathcal{A} \sqcup \mathcal{L}_\infty$, where $\mathcal{L}_\infty$ is the set of parallel classes of lines in $\mathcal{L}_\mathcal{A}$, and let $\mathcal{L}$ consist of $\ell_\infty = \mathcal{L}_\infty$ together with $\bar\ell = \ell \cup \{[\ell]\}$ for each $\ell \in \mathcal{L}_\mathcal{A}$.

Then:

1. $(\mathcal{P}, \mathcal{L}, \in)$ is a synthetic projective plane.
2. For any synthetic projective plane $(\mathcal{P}', \mathcal{L}', I)$ and any line $m \in \mathcal{L}'$, removing $m$ and all points incident with $m$ produces an affine plane whose projective completion is canonically isomorphic to $(\mathcal{P}', \mathcal{L}', I)$. The point bijection fixes each surviving point; the line bijection sends the line at infinity to $m$ and the closure of each surviving line to that original line. A point is incident with a line if and only if their images are incident.

## Expansion

Statement prerequisites:

- [Synthetic projective plane](synthetic-projective-plane.md)

Proof prerequisites:

- [Synthetic projective plane](synthetic-projective-plane.md)

## Sources

- R. Hartshorne, *Foundations of Projective Geometry*, W. A. Benjamin, 1967, Ch. 1, §1, Propositions 1.2–1.3, pp. 6–10.
- H. S. M. Coxeter, [*Projective Geometry*](https://doi.org/10.1007/978-1-4612-6385-2), 2nd ed., Springer, 1987, Ch. 2, §2.1.
