# The native relative singular cohomology dictionary

Choose a common universe for the spaces and the abelian coefficient group $G$. Use $\mathrm{Ab}$, the lifted integer singular chain object, and the existing positive Hom cochain functor. Native homology of the relative Hom cochain complex identifies naturally with $H^n(X,A;G)$ in the vanishing-cochain model, with the specified contravariant pair maps and covariant coefficient maps. Degree zero is the kernel of the relative $d^0$.

## Proof sketch

The kernel-subcomplex isomorphism and the native cocycle-quotient comparison identify the objects. The relative pullback and coefficient formulas give compatible cochain maps, so the same comparison identifies their induced maps. At n=0 the native incoming differential is zero.

## Depends on

- [Relative kernel cochains form a subcomplex](relative-kernel-cochain-subcomplex.md)
- [Relative cochain pullback and coefficient maps](relative-cochain-pullback-and-coefficients.md)
- [Native cochain cohomology as cocycles modulo coboundaries](native-cochain-cohomology-cocycle-quotient.md)
- [The native contravariant pair cochain family](../relative-cochain-sequence/native-pair-hom-cochain-family.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section3.1 pp.197–200, full singular cochain definition, degree-zero computation, relative kernel/extension construction, and extension-coboundary connecting formula; exactness chases use Theorem2.16 pp.116–117 with cochain shape.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-cochain-sequence.json).
