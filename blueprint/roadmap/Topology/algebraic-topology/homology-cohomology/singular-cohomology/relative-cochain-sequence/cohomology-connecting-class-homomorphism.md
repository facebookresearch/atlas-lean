# The extension-coboundary connecting homomorphism

Choose a common universe for the spaces and the abelian coefficient group $G$. Use $\mathrm{Ab}$, the lifted integer singular chain object, and the existing positive Hom cochain functor. The rule $[a]\mapsto[\beta]$, where $b$ extends $a$ and $j^*\beta=db$, defines an additive homomorphism $H^n(A;G)\to H^{n+1}(X,A;G)$ for every $n\geq0$.

## Proof sketch

The two independence lemmas give a well-defined class map. Sums of extensions and sums of their relative preimages prove additivity; zero extensions give zero. This is Hatcher’s positive extension-coboundary formula.

## Depends on

- [The coboundary of an extended subspace cocycle is relative](extended-cocycle-coboundary-is-relative.md)
- [The relative preimage of an extended coboundary is a cocycle](extended-coboundary-relative-cocycle.md)
- [Independence from the choice of cocycle extension](cohomology-connecting-extension-independence.md)
- [Independence from the subspace cocycle representative](cohomology-connecting-representative-independence.md)
- [Native cochain cohomology as cocycles modulo coboundaries](../contravariant-cochain-model/native-cochain-cohomology-cocycle-quotient.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section3.1 pp.197–200, full singular cochain definition, degree-zero computation, relative kernel/extension construction, and extension-coboundary connecting formula; exactness chases use Theorem2.16 pp.116–117 with cochain shape.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-cochain-sequence.json).
