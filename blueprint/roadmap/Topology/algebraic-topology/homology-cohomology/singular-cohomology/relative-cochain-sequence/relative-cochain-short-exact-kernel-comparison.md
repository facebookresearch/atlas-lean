# The native cochain short exact sequence in kernel coordinates

Choose a common universe for the spaces and the abelian coefficient group $G$. Use $\mathrm{Ab}$, the lifted integer singular chain object, and the existing positive Hom cochain functor. The native short exact pair cochain family identifies naturally with the degreewise sequence $0\to\ker i^*\xrightarrow{j^*}C^*(X;G)\xrightarrow{i^*}C^*(A;G)\to0$ of cochain complexes.

## Proof sketch

Kernel comparison identifies the first object and inclusion; restriction is the native Hom map of the chain inclusion. Extension by zero proves restriction onto in each degree. Differential compatibility gives an isomorphism of short complexes, agreeing with the already checked native short-exact witness.

## Depends on

- [The native short exact cochain sequence of a pair](native-relative-cochain-short-exact.md)
- [Relative Hom cochains as the kernel of restriction](../contravariant-cochain-model/relative-hom-cochains-as-restriction-kernel.md)
- [Relative kernel cochains form a subcomplex](../contravariant-cochain-model/relative-kernel-cochain-subcomplex.md)
- [Extension by zero as a degreewise section of restriction](extension-by-zero-cochain-section.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section3.1 pp.197–200, full singular cochain definition, degree-zero computation, relative kernel/extension construction, and extension-coboundary connecting formula; exactness chases use Theorem2.16 pp.116–117 with cochain shape.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-cochain-sequence.json).
