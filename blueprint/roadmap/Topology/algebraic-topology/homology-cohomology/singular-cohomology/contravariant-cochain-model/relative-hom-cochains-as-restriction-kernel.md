# Relative Hom cochains as the kernel of restriction

Choose a common universe for the spaces and the abelian coefficient group $G$. Use $\mathrm{Ab}$, the lifted integer singular chain object, and the existing positive Hom cochain functor. Precomposition with the native chain quotient canonically identifies $\operatorname{Hom}(C_n(X,A),G)$ with $\{\varphi:C_n(X)\to G\mid\varphi i=0\}$. For a literal subspace these are the cochains vanishing on every simplex in $A$.

## Proof sketch

The quotient map is onto, so its Hom map is injective. A homomorphism vanishing on the inclusion has a unique quotient factor by the group cokernel universal property. These inverse maps are additive. The subbasis image comparison turns vanishing on the subgroup into vanishing on each subspace simplex.

## Depends on

- [Singular cochains are all functions on simplices](singular-cochains-as-all-simplex-functions.md)
- [Relative singular chains as the concrete integral quotient](../../singular-homology/integral-native-model-comparisons/integral-relative-cokernel-model.md)
- [The chain image of an arbitrary embedding pair](../../singular-homology/integral-native-model-comparisons/embedding-pair-image-model.md)

## Proof depends on

- [The native chain image of a literal subspace](../../singular-homology/integral-native-model-comparisons/integral-subspace-image-model.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section3.1 pp.197–200, full singular cochain definition, degree-zero computation, relative kernel/extension construction, and extension-coboundary connecting formula; exactness chases use Theorem2.16 pp.116–117 with cochain shape.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-cochain-sequence.json).
