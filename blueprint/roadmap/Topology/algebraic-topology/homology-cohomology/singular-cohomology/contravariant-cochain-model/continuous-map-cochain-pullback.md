# Contravariant cochain pullback by a continuous map

Choose a common universe for the spaces and the abelian coefficient group $G$. Use $\mathrm{Ab}$, the lifted integer singular chain object, and the existing positive Hom cochain functor. A continuous $f:X\to Y$ induces $f^*:C^*(Y;G)\to C^*(X;G)$ by $(f^*\varphi)(\sigma)=\varphi(f\circ\sigma)$. It commutes with coboundaries and satisfies $(gf)^*=f^*g^*$ and $\mathrm{id}^*=\mathrm{id}$.

## Proof sketch

The native Hom cochain functor applies to the opposite singular chain map. The integral map dictionary gives postcomposition on simplices, so precomposition on Hom gives the formula. Associativity and the chain-map equation prove the laws.

## Depends on

- [Singular cochains are all functions on simplices](singular-cochains-as-all-simplex-functions.md)
- [The coboundary in simplex coordinates](singular-cochain-coboundary-face-formula.md)
- [Continuous maps in the integral simplex-sum model](../../singular-homology/integral-native-model-comparisons/integral-space-map-model.md)
- [Hom Cochain Complex Bifunctor Of Functor](../../../../../CategoryTheory/homological-algebra/exact-hom-cochain-sequences-in-both-input-direct/hom-cochain-complex-bifunctor-of-functor.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section3.1 pp.197–200, full singular cochain definition, degree-zero computation, relative kernel/extension construction, and extension-coboundary connecting formula; exactness chases use Theorem2.16 pp.116–117 with cochain shape.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-cochain-sequence.json).
