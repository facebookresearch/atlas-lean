# Extension by zero as a degreewise section of restriction

Choose a common universe for the spaces and the abelian coefficient group $G$. Use $\mathrm{Ab}$, the lifted integer singular chain object, and the existing positive Hom cochain functor. Every subspace $n$-cochain extends to an ambient $n$-cochain by assigning zero to simplices outside the subspace image. This is an additive degreewise section of restriction for every $G$.

## Proof sketch

Use arbitrary simplex functions. Every simplex contained in the embedding image has a unique continuous lift to the second space, so it receives the prescribed value; other simplices receive zero. Restricting recovers the original function. This section is degreewise and is not claimed to commute with coboundary.

## Depends on

- [Singular cochains are all functions on simplices](../contravariant-cochain-model/singular-cochains-as-all-simplex-functions.md)
- [The chain image of an arbitrary embedding pair](../../singular-homology/integral-native-model-comparisons/embedding-pair-image-model.md)
- [Degreewise splitting of the native integral subspace inclusion](native-pair-inclusion-degreewise-split.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section3.1 pp.197–200, full singular cochain definition, degree-zero computation, relative kernel/extension construction, and extension-coboundary connecting formula; exactness chases use Theorem2.16 pp.116–117 with cochain shape.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-cochain-sequence.json).
