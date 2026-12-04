# The complex encoding the full relative homology sequence

Use the unnormalized integral singular-chain model in $\mathrm{Ab}$ with the lifted integer coefficient object, and the canonical comparisons with the native functors. Using the native homology objects and maps, for $P=(X,A,i)$ set $E_{3n}=H_n(X,A)$, $E_{3n+1}=H_n(X)$ and $E_{3n+2}=H_n(A)$. Use the inclusion map $E_{3n+2}\to E_{3n+1}$, quotient map $E_{3n+1}\to E_{3n}$ and native relative boundary $E_{3n+3}\to E_{3n+2}$; the outgoing degree-zero differential is zero. These maps define a nonnegative chain complex $E(P)$, natural under maps of pairs.

## Construction

Every nonnegative index has a unique remainder0,1 or2 modulo3, so the formulas define each object and differential exactly once. The three possible successive composites are zero by inclusion-quotient zero, comp_δ and δ_comp; degree0 has its zero outgoing differential. Pair maps act by their subspace, ambient and relative homology components, and the three naturality squares give a complex morphism. Identity and composition hold componentwise. This is an explicit reindexing of the full Hatcher sequence, assembled from the already native connecting family rather than a new singular homology functor.

## Depends on

- [Chain complexes of abelian groups](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/canonical-cycles-image-and-homology-sequences/chain-complex-methods/chain-complex.md)
- [The native relative singular connecting boundary](../../../../not-yet-classified/relative-homology/relative-connecting-boundary/relative-singular-boundary.md)
- [The native absolute-to-relative homology map](../../../../not-yet-classified/relative-homology/absolute-to-relative-homology/absolute-to-relative-homology-map.md)

## Proof depends on

- [Subspace classes vanish in relative homology](../../../../not-yet-classified/relative-homology/absolute-to-relative-homology/subspace-to-relative-homology-zero.md)
- [The connecting map kills quotient images](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-of-short-exact-complexes/connecting-morphism-construction/quotient-homology-then-boundary-zero.md)
- [The inclusion kills connecting images](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-of-short-exact-complexes/connecting-morphism-construction/boundary-then-inclusion-homology-zero.md)
- [Naturality of the subspace inclusion on homology](subspace-homology-map-pair-naturality.md)
- [Naturality of the absolute-to-relative homology map](../../../../not-yet-classified/relative-homology/absolute-to-relative-homology/absolute-relative-homology-map-naturality.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section2.1 pp.116–117, full lifting definition and proof of Theorem2.16; pp.117–118, relative class formula, naturality of pair maps and degree-zero termination.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-homology-connecting-sequence.json).
