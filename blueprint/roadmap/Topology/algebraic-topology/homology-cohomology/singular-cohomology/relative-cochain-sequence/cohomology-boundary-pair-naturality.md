# Contravariant pair naturality of the cohomology boundary

Choose a common universe for the spaces and the abelian coefficient group $G$. Use $\mathrm{Ab}$, the lifted integer singular chain object, and the existing positive Hom cochain functor. For a pair map $(X,A)\to(Y,B)$, the cohomological connecting square commutes with subspace pullback and relative pullback in the contravariant direction.

## Proof sketch

Pull back an extension of a cocycle on B along the ambient map. The pair square makes it extend the pulled-back cocycle on A. Coboundary commutes with pullback, and the relative kernel comparison identifies the pulled-back β. Extension-independence proves the class square; native δ_naturality gives the same square for the native short-complex morphism.

## Depends on

- [Contravariant cochain pullback by a continuous map](../contravariant-cochain-model/continuous-map-cochain-pullback.md)
- [Relative cochain pullback and coefficient maps](../contravariant-cochain-model/relative-cochain-pullback-and-coefficients.md)
- [The extension-coboundary connecting homomorphism](cohomology-connecting-class-homomorphism.md)
- [The native cochain short exact sequence in kernel coordinates](relative-cochain-short-exact-kernel-comparison.md)

## Proof depends on

- [Naturality of the connecting morphism](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-of-short-exact-complexes/connecting-morphism-naturality/connecting-morphism-naturality.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section3.1 pp.197–200, full singular cochain definition, degree-zero computation, relative kernel/extension construction, and extension-coboundary connecting formula; exactness chases use Theorem2.16 pp.116–117 with cochain shape.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-cochain-sequence.json).
