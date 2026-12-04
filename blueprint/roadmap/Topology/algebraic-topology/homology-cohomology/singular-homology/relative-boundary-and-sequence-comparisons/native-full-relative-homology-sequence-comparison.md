# The natural full relative homology sequence comparison

Use the unnormalized integral singular-chain model in $\mathrm{Ab}$ with the lifted integer coefficient object, and the canonical comparisons with the native functors. The complex $E(P)$ encoding the native nonnegative relative homology sequence, terminated by $H_0(X,A)\to0$, is canonically naturally identified with the classical integral long exact sequence of an embedding pair and is exact in every degree. Its maps are inclusion on cycles, quotient on cycles and the positive lifted-boundary class map. For a literal subspace this is $\delta[c]=[dc]$ in the subspace model.

## Proof sketch

The object-level six-term identifications use a single homology comparison in each degree, so overlapping segments agree. The native six-term theorem gives forward zero composites and interior exactness; the three full reverse diagram chases identify the concrete image/kernel equalities at indices3n+1,3n+2 and3n+3. At index0 the exact tail is constructed separately by actual quotient-cycle lifting. Pair maps commute with inclusion by the inclusion square, quotient by native quotient naturality, and boundary by the lifted connecting naturality square and the native boundary family. Thus the identifications assemble into the indexed complex E naturally for every degree. The empty-pair reduction fixes the absolute convention and the endpoint. Negative classical groups may be extended by zero; no negative native homology index is introduced.

## Depends on

- [The complex encoding the full relative homology sequence](full-relative-sequence-complex.md)
- [The native six-term relative segment in classical cycle coordinates](native-six-term-relative-segment-class-comparison.md)
- [The exact degree-zero tail of a singular pair](integral-relative-degree-zero-exact-tail.md)
- [Naturality of the lifted connecting class map](connecting-class-map-naturality.md)
- [Naturality of the subspace inclusion on homology](subspace-homology-map-pair-naturality.md)
- [Reduction of the relative sequence of the native empty pair](empty-pair-relative-sequence-reduction.md)
- [The native relative singular connecting boundary](../../../../not-yet-classified/relative-homology/relative-connecting-boundary/relative-singular-boundary.md)

## Proof depends on

- [A class killed by the quotient comes from the subspace](kernel-quotient-homology-lifts-to-subspace.md)
- [A class killed by the connecting map lifts to an ambient cycle](kernel-connecting-map-lifts-to-ambient-cycle.md)
- [A subspace class killed in the ambient complex comes from the connecting map](kernel-inclusion-homology-comes-from-boundary.md)
- [The connecting map kills quotient images](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-of-short-exact-complexes/connecting-morphism-construction/quotient-homology-then-boundary-zero.md)
- [The inclusion kills connecting images](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-of-short-exact-complexes/connecting-morphism-construction/boundary-then-inclusion-homology-zero.md)
- [Naturality of the absolute-to-relative homology map](../../../../not-yet-classified/relative-homology/absolute-to-relative-homology/absolute-relative-homology-map-naturality.md)
- [Concrete exactness as element lifting](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-in-concrete-abelian-categories/exactness-and-element-lifting/abelian-exactness-element-criterion.md)
- [Exactness of the six-term segments of the long exact homology sequence](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/long-exact-homology-sequence.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section2.1 pp.116–117, full lifting definition and proof of Theorem2.16; pp.117–118, relative class formula, naturality of pair maps and degree-zero termination.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-homology-connecting-sequence.json).
