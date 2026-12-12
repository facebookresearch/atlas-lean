# Goldberg-Coxeter Classification of Icosahedral Fullerenes

Every fullerene with icosahedral rotational symmetry is a Goldberg-Coxeter fullerene $\mathrm{GC}_{i,j}$ with $20(i^2+ij+j^2)$ vertices; it is achiral of type $I_h$ exactly when $j=0$ or $i=j$.

A fullerene graph is a finite $3$-connected $3$-regular plane graph all of whose faces are pentagons or hexagons; its automorphism group $\operatorname{Aut}(F)$ is the group of graph automorphisms, which by $3$-connectivity coincides with the group of automorphisms of the spherical map, each either orientation-preserving or orientation-reversing. Say $F$ has icosahedral symmetry if $\operatorname{Aut}(F)$ contains a subgroup of orientation-preserving automorphisms isomorphic to the alternating group $A_5$.

Let $\omega=e^{\pi\sqrt{-1}/3}$, so that the Eisenstein integers $\mathbb{Z}[\omega]$ form the triangular lattice. For integers $i\ge j\ge 0$ with $i\ge 1$ put $z=i+j\omega$ and replace each face of the icosahedron by a copy of the lattice triangle with vertices $0$, $z$ and $\omega z$, glued compatibly along edges. The resulting triangulation of the sphere has $10(i^2+ij+j^2)+2$ vertices, twelve of degree $5$ and the rest of degree $6$; its dual is the Goldberg-Coxeter fullerene $\mathrm{GC}_{i,j}$ (with $\mathrm{GC}_{1,0}$ the dodecahedron and $\mathrm{GC}_{1,1}$ the truncated icosahedron).

Theorem. (i) For all integers $i\ge j\ge 0$ with $i\ge 1$, $\mathrm{GC}_{i,j}$ is a fullerene graph with icosahedral symmetry and

$$
|V(\mathrm{GC}_{i,j})|=20\,(i^2+ij+j^2).
$$

(ii) Every fullerene graph with icosahedral symmetry is isomorphic to $\mathrm{GC}_{i,j}$ for exactly one such pair $(i,j)$.

(iii) $\operatorname{Aut}(\mathrm{GC}_{i,j})\cong A_5\times\mathbb{Z}/2$ (point group $I_h$, containing orientation-reversing automorphisms) if $ij(i-j)=0$, that is if $j=0$ or $i=j$; otherwise $\operatorname{Aut}(\mathrm{GC}_{i,j})\cong A_5$ (point group $I$, chiral).

## Context

Icosahedral fullerenes include buckminsterfullerene and the giant onion-shell cages, and the same $i^2+ij+j^2$ triangulation numbers govern the Caspar-Klug classification of icosahedral virus capsids. The theorem gives a complete parametrization of the most symmetric carbon cages.

## Depends on

None.

## Proof depends on

None.

## Expansion

In the dual triangulation an order-$5$ rotation must fix a degree-$5$ vertex, so icosahedral symmetry places the twelve degree-$5$ vertices in one orbit at the vertices of an icosahedron. Away from these vertices the triangulation is locally the flat triangular lattice, so the geodesic joining two adjacent degree-$5$ vertices develops to a lattice vector $z=i+j\omega$, which symmetry forces to be the same for all twelve pentagon neighbours; cutting along these geodesics yields twenty congruent lattice triangles and identifies the triangulation as the construction above, with mirror images $(i,j)$ and $(j,i)$ giving isomorphic graphs. A reflection of the lattice preserves the triangle $0,z,\omega z$ up to rotation exactly when $z$ is parallel to a lattice mirror, that is $j=0$ or $i=j$, and finite subgroups of $O(3)$ containing $I$ are only $I$ and $I_h$. Prerequisites: duality between fullerenes and triangulations with degrees $5$ and $6$, a polyhedral realization of $\operatorname{Aut}(F)$ by isometries, the classification of finite subgroups of $O(3)$, flat development of degree-$6$ regions, and the Eisenstein-lattice symmetry computation.

## Sources

- D. L. D. Caspar, A. Klug, Physical principles in the construction of regular viruses, Cold Spring Harbor Symposia on Quantitative Biology 27 (1962) 1-24. [doi:10.1101/SQB.1962.027.001.005](https://doi.org/10.1101/SQB.1962.027.001.005)
- P. W. Fowler, D. E. Manolopoulos, An Atlas of Fullerenes, Oxford University Press (1995), Ch. 3. [Dover edition](https://store.doverpublications.com/products/9780486453620)
