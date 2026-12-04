# Classes killed by restriction come from relative cohomology

Choose a common universe for the spaces and the abelian coefficient group $G$. Use $\mathrm{Ab}$, the lifted integer singular chain object, and the existing positive Hom cochain functor. For all $n\geq0$, $\ker i^*\subseteq\operatorname{im}j^*$ on cohomology.

## Proof sketch

If an ambient cocycle b restricts to dθ for n>0, extend θ to Θ and replace b by b−dΘ. It is a relative cocycle representing the same ambient class. At n=0 the restriction class zero means the restricted cocycle is itself zero, since no incoming boundary exists; b already lies in the relative kernel.

## Depends on

- [Extension by zero as a degreewise section of restriction](extension-by-zero-cochain-section.md)
- [The native cochain short exact sequence in kernel coordinates](relative-cochain-short-exact-kernel-comparison.md)
- [Native cochain cohomology as cocycles modulo coboundaries](../contravariant-cochain-model/native-cochain-cohomology-cocycle-quotient.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section3.1 pp.197–200, full singular cochain definition, degree-zero computation, relative kernel/extension construction, and extension-coboundary connecting formula; exactness chases use Theorem2.16 pp.116–117 with cochain shape.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-cochain-sequence.json).
