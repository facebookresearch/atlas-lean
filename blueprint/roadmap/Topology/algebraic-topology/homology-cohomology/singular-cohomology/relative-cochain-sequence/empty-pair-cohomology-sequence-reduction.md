# The empty-pair cohomology reduction

Choose a common universe for the spaces and the abelian coefficient group $G$. Use $\mathrm{Ab}$, the lifted integer singular chain object, and the existing positive Hom cochain functor. For the native pair $(X,\mathrm{PEmpty})$, relative cochains and cohomology identify canonically with the absolute ones, $j^*$ is the identity in these coordinates, subspace cohomology is zero, and all connecting maps are zero. The literal empty subtype pair is transported through its canonical pair isomorphism.

## Proof sketch

The chain quotient by the zero empty chain object is an isomorphism. Contravariant Hom of that isomorphism gives the cochain identification, which agrees with the kernel of zero restriction. Empty subspace cochains vanish, so every boundary has zero source. The identity ambient and unique empty-domain isomorphism handles the literal empty subtype.

## Depends on

- [Relative Hom cochains as the kernel of restriction](../contravariant-cochain-model/relative-hom-cochains-as-restriction-kernel.md)
- [Relative kernel cochains form a subcomplex](../contravariant-cochain-model/relative-kernel-cochain-subcomplex.md)
- [Cochains and cohomology of an empty space](../contravariant-cochain-model/empty-space-cochains-and-cohomology-zero.md)
- [Relative singular chains as the concrete integral quotient](../../singular-homology/integral-native-model-comparisons/integral-relative-cokernel-model.md)
- [The native contravariant pair cochain family](native-pair-hom-cochain-family.md)

## Proof depends on

- [The native relative singular cohomology dictionary](../contravariant-cochain-model/relative-singular-cohomology-native-dictionary.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section3.1 pp.197–200, full singular cochain definition, degree-zero computation, relative kernel/extension construction, and extension-coboundary connecting formula; exactness chases use Theorem2.16 pp.116–117 with cochain shape.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-cochain-sequence.json).
