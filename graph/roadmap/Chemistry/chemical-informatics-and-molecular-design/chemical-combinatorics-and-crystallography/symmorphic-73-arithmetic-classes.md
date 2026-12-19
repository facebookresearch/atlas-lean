# Classification of the 73 Arithmetic Crystal Classes

In three dimensions there are exactly 73 arithmetic crystal classes, the integral equivalence classes of point groups acting on their lattices, and they correspond bijectively to the 73 symmorphic space groups.

An arithmetic crystal class in dimension $3$ is a conjugacy class, under $GL(3,\mathbb{Z})$, of finite subgroups $P\leq GL(3,\mathbb{Z})$; equivalently a pair consisting of a lattice $L\subset\mathbb{R}^3$ and a finite group of linear maps preserving $L$, up to linear isomorphisms carrying one pair to the other. For a finite $P\leq GL(3,\mathbb{Z})$ the symmorphic space group $\mathbb{Z}^3\rtimes P$ is the group of affine maps $x\mapsto Ax+b$ with $A\in P$ and $b\in\mathbb{Z}^3$. For a crystallographic group $G\leq\mathrm{Isom}(\mathbb{R}^3)$ with translation lattice $T$ and point group $r(G)$, its arithmetic class is the $GL(3,\mathbb{Z})$-class of the matrix group expressing the action of $r(G)$ on $T$ in a basis of $T$.

**Theorem.**

1. There are exactly 73 conjugacy classes of finite subgroups of $GL(3,\mathbb{Z})$.
2. For finite $P,P'\leq GL(3,\mathbb{Z})$, the groups $\mathbb{Z}^3\rtimes P$ and $\mathbb{Z}^3\rtimes P'$ are isomorphic if and only if $P$ and $P'$ are conjugate in $GL(3,\mathbb{Z})$; hence there are exactly 73 symmorphic space groups up to isomorphism.
3. Every three-dimensional crystallographic group has a well-defined arithmetic class, and a space group is isomorphic to a symmorphic one exactly when it is a split extension of its translation lattice by its point group; each of the 230 space-group types lies in exactly one of the 73 classes, and each class contains exactly one symmorphic type.

## Context

Arithmetic classes refine the 32 geometric crystal classes by recording how the point group sits on the lattice, for example distinguishing primitive from centred settings; they organize the space-group tables and determine systematic absences in diffraction.

## Depends on

- [Bieberbach First Theorem on Crystallographic Groups](bieberbach-first-theorem.md)

## Proof depends on

- [Bieberbach First Theorem on Crystallographic Groups](bieberbach-first-theorem.md)
- [Classification of the 32 Crystallographic Point Groups](crystallographic-point-groups-32.md)
- [Classification of the 14 Bravais Lattices](bravais-lattices-14.md)

## Expansion

For part 1, each finite $P\leq GL(3,\mathbb{Z})$ preserves a positive definite form, so it is conjugate in $GL(3,\mathbb{R})$ to a subgroup of $O(3)$ and lies over one of the 32 geometric classes; for each geometric class one enumerates its $\mathbb{Z}$-forms via the invariant lattices of the 14 Bravais types and the possible centrings, using the theory of integral representations of finite groups, and checks inequivalence by invariants such as the lattice of fixed vectors and the cohomology $H^1(P,\mathbb{Z}^3)$. For part 2, the translation subgroup is the unique maximal abelian normal subgroup of finite index in a space group, guaranteed by Bieberbach's theorem, so an isomorphism of space groups restricts to the lattices and intertwines the point-group actions, giving integral conjugacy; the converse is direct. Part 3 follows because the arithmetic class depends only on the conjugation action of $G/T$ on $T$, and the split extension with the same action is the symmorphic representative. Prerequisites are integral representation theory of the 32 point groups, the characteristic property of the translation subgroup, and the classification of extensions by group cohomology.

## Sources

- [International Tables for Crystallography Vol. A: Space-Group Symmetry (M. I. Aroyo ed.), 6th ed., IUCr/Wiley (2016), Ch. 1.3](https://doi.org/10.1107/97809553602060000114)
