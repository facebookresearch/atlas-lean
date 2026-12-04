# The weak geometric realization of a simplicial complex

Let K be a family of finite nonempty vertex subsets closed under passage to nonempty subsets. For each sigma in K use its standard barycentric simplex. Form the quotient of the disjoint union of these simplices by equality of their finitely supported barycentric coordinates; give it the final topology from all closed simplex maps. This is the weak geometric realization used by I05/I08, not the bare combinatorial complex or a simplicial set.

## Construction

Face inclusions extend barycentric coordinates by zero, so the quotient relation and simplex maps are well-defined. Coordinate functions are continuous on each simplex and distinguish points, proving Hausdorffness. Each closed simplex map is a continuous injection from a compact Hausdorff simplex and hence a closed embedding. The final topology is precisely the stated weak topology. The actual geometric/native carrier representation remains H16; no generic-witness credit is created.

## Depends on

- [topological space](../../../../../../topological-spaces/topological-space.md)
- [quotient topology](../../../../../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)

## Sources

- A. Hatcher, Algebraic Topology, CambridgeUniversityPress2002, author text — [checked source](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §2.1 pp.103–104 and107, standard barycentric simplices, face quotient/weak topology and the explicit abstract simplicial-complex construction.
- S. Illman, The Equivariant Triangulation Theorem for Actions of Compact Lie Groups, MathAnn262(1983),487–501 — [checked source](https://gdz.sub.uni-goettingen.de/mets/PPN235181684_0262.xml), Illman1983 Definition5.1 pp.496–497, weak simplicial topology.

## Expansion

- Geometric weak simplicial realization and finite equivariant triangulation data: Represent the actual geometric weak realization of an abstract simplicial complex, or a precisely typed equivalent closed-simplex presentation; Supply the finite orbit triangulation and chart data required by I05; Keep the source proofs of compact finite support and orbit-disk characteristic maps; do not replace the geometric topology by the bare combinatorial complex or a simplicial-set carrier.
