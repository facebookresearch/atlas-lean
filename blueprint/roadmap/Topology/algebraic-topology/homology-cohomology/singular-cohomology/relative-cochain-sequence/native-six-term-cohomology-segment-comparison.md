# The native six-term cohomology segment in classical coordinates

Choose a common universe for the spaces and the abelian coefficient group $G$. Use $\mathrm{Ab}$, the lifted integer singular chain object, and the existing positive Hom cochain functor. At indices $(n,n+1)$ of the positive cochain shape, the native five-arrow family identifies with $H^n(X,A;G)\to H^n(X;G)\to H^n(A;G)\to H^{n+1}(X,A;G)\to H^{n+1}(X;G)\to H^{n+1}(A;G)$ with inclusion, restriction and positive boundary maps.

## Proof sketch

Use the cocycle comparisons at all six objects. Kernel inclusion and restriction identify the two Hom chain maps, and the native boundary comparison gives the middle square. The native exactSequenceFunctorOfFamily is applied to the actual short exact cochain family, with ComplexShape.up ℕ; its six-term exactness theorem applies to these cochains.

## Depends on

- [The native cochain short exact sequence in kernel coordinates](relative-cochain-short-exact-kernel-comparison.md)
- [The native absolute singular cohomology dictionary](../contravariant-cochain-model/absolute-singular-cohomology-native-dictionary.md)
- [The native relative singular cohomology dictionary](../contravariant-cochain-model/relative-singular-cohomology-native-dictionary.md)
- [The positive native cohomological connecting formula](native-cohomology-boundary-positive-formula.md)
- [Exact Sequence Functor Of Family](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/functorial-exact-six-term-homology-sequences/exact-sequence-functor-of-family.md)

## Proof depends on

- [Exactness of the six-term segments of the long exact homology sequence](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/long-exact-homology-sequence.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section3.1 pp.197–200, full singular cochain definition, degree-zero computation, relative kernel/extension construction, and extension-coboundary connecting formula; exactness chases use Theorem2.16 pp.116–117 with cochain shape.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-cochain-sequence.json).
