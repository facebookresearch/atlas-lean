# The native contravariant pair cochain family

Choose a common universe for the spaces and the abelian coefficient group $G$. Use $\mathrm{Ab}$, the lifted integer singular chain object, and the existing positive Hom cochain functor. The native singular-pair short-complex family, after opposite short complexes and the existing Hom cochain functor, gives a family on $\mathrm{TopPair}^{op}$ with object order $\operatorname{Hom}(C_*(X,A),G)\to\operatorname{Hom}(C_*(X),G)\to\operatorname{Hom}(C_*(A),G)$. Pair maps reverse direction; coefficient maps act covariantly.

## Construction

Compose the opposite of the native chain short-complex family with ShortComplex.opFunctor and the Hom functor prolonged to short complexes. Its maps are the three reversed Hom maps in the order quotient, ambient, subspace. The coefficient bifunctor supplies postcomposition on the three objects and their commuting squares.

## Depends on

- [The native short-complex family of singular pairs](../../../../not-yet-classified/relative-homology/pair-short-exact-family/singular-pair-short-complex-functor.md)
- [Hom Cochain Short Complex](../../../../../CategoryTheory/homological-algebra/exact-hom-cochain-sequences-in-both-input-direct/hom-cochain-short-complex.md)
- [Hom Cochain Complex Bifunctor](../../../../../CategoryTheory/homological-algebra/contravariant-hom-cochains-of-natural-index-chai/hom-cochain-complex-bifunctor.md)

## Proof depends on

- [Opposite short complexes reverse the object order](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/category-of-short-complexes/native-opposites-and-mapping/opposite-short-complex-functor.md)
- [Mapping a short complex through a functor](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/category-of-short-complexes/native-opposites-and-mapping/map-short-complex-by-a-functor.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section3.1 pp.197–200, full singular cochain definition, degree-zero computation, relative kernel/extension construction, and extension-coboundary connecting formula; exactness chases use Theorem2.16 pp.116–117 with cochain shape.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-cochain-sequence.json).
