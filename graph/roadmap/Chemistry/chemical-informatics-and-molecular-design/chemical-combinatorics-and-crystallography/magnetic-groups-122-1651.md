# Classification of Magnetic Point Groups and Magnetic Space Groups

Adjoining time reversal to crystallographic symmetry yields exactly 122 magnetic point groups (32 ordinary, 32 grey, 58 black-white) and exactly 1651 magnetic space groups (230, 230, 674 and 517 of the four Shubnikov types).

Let $\theta$ denote time reversal, an element of order 2 commuting with all spatial operations. For a group $G$ of spatial symmetries, a magnetic group with spatial group $G$ is a subgroup $M\leq G\times\{1,\theta\}$ whose image under projection to $G$ is $G$. With $H=M\cap G$, exactly one of the following holds: $M=G$ (type I, ordinary); $M=G\times\{1,\theta\}$ (type II, grey); or $H$ has index 2 in $G$ and $M=H\cup\theta(G\setminus H)$ (black-white). For $G$ a space group with translation lattice $T$, a black-white group is of type III if $T\leq H$ and of type IV if $T\not\leq H$. Magnetic space groups are counted up to conjugation by affine transformations of $\mathbb{R}^3$ (extended trivially to $\theta$), and magnetic point groups up to conjugation in $O(3)$.

**Theorem.**

1. There are exactly 122 magnetic point groups: 32 of type I, 32 of type II and 58 black-white, the last corresponding to conjugacy classes of pairs (crystallographic point group, subgroup of index 2).
2. There are exactly 1651 magnetic space groups: 230 of type I, 230 of type II, 674 of type III and 517 of type IV.

## Context

Magnetic groups describe the symmetry of ordered magnetic structures, in which spins reverse under time reversal; they are used to classify magnetic structures in neutron diffraction, to determine allowed magnetoelectric tensors, and to classify magnetic topological materials.

## Depends on

None.

## Proof depends on

- [Bieberbach First Theorem on Crystallographic Groups](bieberbach-first-theorem.md)
- [Classification of the 32 Crystallographic Point Groups](crystallographic-point-groups-32.md)

## Expansion

The trichotomy follows since $H$ is the kernel of the homomorphism $M\to\{1,\theta\}$ composed with the identification of $M$ with $G$ when $\theta\notin M$, and $M$ contains $\theta$ exactly in type II. Black-white groups with spatial group $G$ correspond bijectively to index-2 subgroups of $G$, and two are equivalent exactly when the pairs $(G,H)$ are conjugate by an affine map normalizing $G$. For point groups one enumerates index-2 subgroups of each of the 32 groups up to the normalizer action, obtaining 58. For space groups, an index-2 subgroup either contains $T$, giving a translationengleiche subgroup determined by an index-2 subgroup of the point group, or has the same point group and a sublattice of index 2, and both cases are enumerated over the 230 space groups up to affine normalizers, giving 674 and 517. Prerequisites are the 230 space-group classification, affine normalizers of space groups, and the computational enumeration of index-2 subgroups with equivalence testing.

## Sources

- [D. B. Litvin, Magnetic Group Tables: 1-, 2- and 3-Dimensional Magnetic Subperiodic Groups and Magnetic Space Groups, International Union of Crystallography (2013)](https://doi.org/10.1107/9780955360220001)
