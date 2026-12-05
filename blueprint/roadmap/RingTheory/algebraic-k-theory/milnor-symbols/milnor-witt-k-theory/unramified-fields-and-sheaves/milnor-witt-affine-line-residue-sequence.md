# The affine-line Milnor–Witt residue sequence

For every field F and integer n there is a short exact sequence 0→K_n^MW(F)→K_n^MW(F(T))→⊕_(P monic irreducible)K_(n−1)^MW(F[T]/P)→0, with P normalized as uniformizer at its closed point.

## Proof sketch

The constant-field inclusion has the retraction alpha↦partial_T([T]alpha). The degree filtration and its graded residue isomorphisms show that a residue-free class lies in L_0. For a specified finite residue family, lift its largest-degree components and then recursively cancel the smaller-degree residues. The decreasing degrees terminate and give surjectivity. The action of constant unit symbols retains its epsilon sign; no unsigned left-module convention is assumed.

## Depends on

- [The uniformizer residue map](../residue-maps/milnor-witt-uniformizer-residue.md)

## Proof depends on

- [The graded polynomial residue isomorphism](milnor-witt-polynomial-graded-residue.md)
- [Finite support of Milnor–Witt residues](../residue-maps/milnor-witt-residue-finite-support.md)

## Sources

- Morel, A¹-Algebraic Topology over a Field, Lecture Notes in Mathematics 2052 (2012) — [source edition](https://doi.org/10.1007/978-3-642-29514-0), Published Theorem 3.24; checked author Theorem 2.24, entire degree-filtration proof, printed pp. 72–76.
