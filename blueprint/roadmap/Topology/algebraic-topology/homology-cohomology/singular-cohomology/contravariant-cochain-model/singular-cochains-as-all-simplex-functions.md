# Singular cochains are all functions on simplices

Choose a common universe for the spaces and the abelian coefficient group $G$. Use $\mathrm{Ab}$, the lifted integer singular chain object, and the existing positive Hom cochain functor. For every $n\geq0$, the native Hom cochains of the integral singular chain complex are canonically isomorphic to all functions $(\Delta^n\to X)\to G$, with pointwise addition. No finite-support condition is imposed on a cochain.

## Proof sketch

Evaluate a homomorphism on each integer simplex generator. Conversely, an arbitrary function extends to a homomorphism by summing integer multiples of its values over the finite support of each chain. These maps are inverse by the free coproduct universal property. Coefficient lifts are removed by the canonical additive equivalences.

## Depends on

- [Integral singular chains as explicit simplex sums](../../singular-homology/integral-native-model-comparisons/integral-simplex-sum-model.md)
- [Hom Cochain Complex Functor obj X](../../../../../CategoryTheory/homological-algebra/contravariant-hom-cochains-of-natural-index-chai/hom-cochain-complex-functor-obj-x.md)

## Proof depends on

- [The positive native Hom cochain differential](positive-hom-cochain-model.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section3.1 pp.197–200, full singular cochain definition, degree-zero computation, relative kernel/extension construction, and extension-coboundary connecting formula; exactness chases use Theorem2.16 pp.116–117 with cochain shape.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-cochain-sequence.json).
