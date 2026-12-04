# Native cochain cohomology as cocycles modulo coboundaries

For a nonnegative cochain complex $D$ in $\mathrm{Ab}$, native degree-$n$ homology for shape $\mathrm{up}\,\mathbb N$ is naturally $Z^n(D)/B^n(D)$. Induced cohomology maps send $[z]$ to its cochain-map image. In degree zero the incoming map is zero, so $H^0(D)=\ker d^0$.

## Proof sketch

Apply the concrete abelian short-complex homology isomorphism to D.sc n. Its outgoing map is d_n,n+1; its incoming map is d_(n−1),n for n>0 and the native default d_0,0=0 for n=0. Compatible kernel/quotient map data give naturality, using the existing homology-data square. This uses the already constructed cochain complex, not homology of the original chain complex.

## Depends on

- [Homology in a chosen degree as a functor](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-of-a-complex-in-a-given-degree/native-degree-homology/homology-functor.md)
- [Concrete homology of a short complex of abelian groups](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-in-concrete-abelian-categories/native-cycle-quotients/abelian-homology-isomorphism.md)

## Proof depends on

- [Naturality through chosen left homology data](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-of-a-short-complex/native-homology-map-data/homology-data-naturality.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section3.1 pp.197–200, full singular cochain definition, degree-zero computation, relative kernel/extension construction, and extension-coboundary connecting formula; exactness chases use Theorem2.16 pp.116–117 with cochain shape.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-cochain-sequence.json).
