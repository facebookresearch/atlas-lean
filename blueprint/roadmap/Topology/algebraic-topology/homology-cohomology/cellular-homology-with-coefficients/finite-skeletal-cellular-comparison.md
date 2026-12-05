# The cellular kernel/image computation with arbitrary coefficients

For n≥0, the homology in degree n of C_*^{cell}(X;Z)⊗G is naturally Hn(Xn+1;G), and higher skeletal inclusions preserve that group. The degree-zero assertion uses unreduced groups.

## Proof sketch

Absolute skeletal vanishing makes Hn(Xn;G)→Hn(Xn,Xn−1;G) injective and makes Hn−1(Xn−1;G)→Hn−1(Xn−1,Xn−2;G) injective. Consequently ker(dn) is the image of Hn(Xn;G). The next pair exact sequence identifies its quotient by im(dn+1) with Hn(Xn+1;G), since the latter pair has relative degree-n group zero. For n=0 the first map is the vertex-group identity because X−1 is empty. Higher relative cell dimensions give the stabilized homology isomorphisms. All maps are the actual connecting/inclusion maps on the coefficient chain sequences.

## Depends on

- [Relative homology of consecutive CW skeleta with all coefficients](relative-skeletal-coefficient-groups.md)
- [The same integral cellular boundary matrix acts on every coefficient group](cellular-boundary-coefficient-matrix.md)

## Proof depends on

- [The homology sequence of a pair with coefficients](../singular-homology/homology-exact-sequences/homology-les-pair-coefficients.md)
- [Singular homology above the dimension of a CW skeleton](absolute-skeletal-homology-vanishing.md)
- [Exactness of the six-term segments of the long exact homology sequence](../../../../CategoryTheory/homological-algebra/complexes-and-homology/long-exact-homology-sequence.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §2.1 Example2.23 pp125–126; §2.2 Lemma2.34 and Theorem2.35 pp139–140; Homology with Coefficients; AppendixA PropositionA.1 p520.
