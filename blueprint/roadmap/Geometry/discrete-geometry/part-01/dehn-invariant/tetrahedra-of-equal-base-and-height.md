# Tetrahedra of equal base and height that are not scissors congruent

There are two tetrahedra in $\mathbb{R}^3$ with congruent bases and equal heights, and therefore equal volumes, that are neither equidecomposable nor equicomplementable. An example is the pair

$$T_1 = \operatorname{conv}\{0, e_1, e_2, e_3\}, \qquad T_2 = \operatorname{conv}\{0, e_1, e_2, e_2 + e_3\},$$

where $e_1, e_2, e_3$ is the standard basis: both have the triangle with vertices $0, e_1, e_2$ as base and height $1$ over it.

**Proof.** If two polyhedra are equidecomposable or equicomplementable, they have the same Dehn invariant. The tetrahedron $T_2$ has edges of lengths $1, 1, 1, \sqrt 2, \sqrt 2, \sqrt 3$ with dihedral angles $\pi/2, \pi/4, \pi/4, \pi/2, \pi/2, \pi/3$, all rational multiples of $\pi$, so its Dehn invariant is $0$. The tetrahedron $T_1$ has three edges of length $1$ with dihedral angle $\pi/2$ and three edges of length $\sqrt 2$ with dihedral angle $\arccos(1/\sqrt 3)$, so its Dehn invariant is $3\sqrt 2 \otimes \arccos(1/\sqrt 3)$. Since $2 \arccos(1/\sqrt 3) = \pi - \arccos(1/3)$ and $\arccos(1/3)$ is not a rational multiple of $\pi$, neither is $\arccos(1/\sqrt 3)$, and the Dehn invariant of $T_1$ is not $0$.

## Depends on

- [Scissors congruence of polyhedra](scissors-congruence-of-polyhedra.md)

## Proof depends on

- [Nonvanishing of an edge term in the Dehn group](tmul-ne-zero-of-irrational.md)
- [The dihedral angle of the regular tetrahedron is not a rational multiple of π](arccos-one-third-div-pi-irrational.md)

## Expansion

This page is still to be broken down. The step that has no page is the invariance of the Dehn invariant: equidecomposable and equicomplementable polyhedra have equal Dehn invariants. A good expansion states it on a page of its own, once polyhedra and their edges have a definition page, and has a page for the edge lists of $T_1$ and $T_2$ with their Dehn invariants.

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 3, p. 449, which asks for two such tetrahedra. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- M. Dehn, *Ueber den Rauminhalt*, Math. Ann. 55 (1901), 465–478: the necessary condition for two polyhedra to be equidecomposable or equicomplementable is the theorem on p. 478 (read in the scan of the volume).
- M. Aigner and G. M. Ziegler, *Proofs from THE BOOK*, 6th ed., Springer, 2018, chapter "Hilbert's third problem: decomposing polyhedra", for this pair of tetrahedra.
