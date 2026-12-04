# The native short exact cochain sequence of a pair

Choose a common universe for the spaces and the abelian coefficient group $G$. Use $\mathrm{Ab}$, the lifted integer singular chain object, and the existing positive Hom cochain functor. For every embedding pair and every $G$, the actual native reversed Hom cochain sequence $0\to C^*(X,A;G)\to C^*(X;G)\to C^*(A;G)\to0$ is short exact.

## Proof sketch

The original native chain family is short exact, and the explicit transported degreewise retractions give the hypothesis of the existing Hom short-exact theorem. Apply that theorem to each pair and coefficient group. Its proof forms a splitting in each degree, opposites it and maps through additive Yoneda; no chain-level splitting or injective coefficient is used.

## Depends on

- [The native contravariant pair cochain family](native-pair-hom-cochain-family.md)
- [Degreewise splitting of the native integral subspace inclusion](native-pair-inclusion-degreewise-split.md)
- [Short exactness of the native singular pair complex](../../../../not-yet-classified/relative-homology/pair-short-exact-family/singular-pair-short-complex-short-exact.md)
- [Hom Cochain Short Complex short Exact of degreewise split Mono](../../../../../CategoryTheory/homological-algebra/exact-hom-cochain-sequences-in-both-input-direct/hom-cochain-short-complex-short-exact-of.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section3.1 pp.197–200, full singular cochain definition, degree-zero computation, relative kernel/extension construction, and extension-coboundary connecting formula; exactness chases use Theorem2.16 pp.116–117 with cochain shape.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-cochain-sequence.json).
