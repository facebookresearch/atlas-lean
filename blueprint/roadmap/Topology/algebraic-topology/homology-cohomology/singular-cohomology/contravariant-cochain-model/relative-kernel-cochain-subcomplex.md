# Relative kernel cochains form a subcomplex

Choose a common universe for the spaces and the abelian coefficient group $G$. Use $\mathrm{Ab}$, the lifted integer singular chain object, and the existing positive Hom cochain functor. The kernel of restriction in every degree is preserved by the positive coboundary, and the relative Hom comparison is an isomorphism of cochain complexes onto that subcomplex.

## Proof sketch

The chain inclusion commutes with boundary. Thus (dφ)i=φ(di)=φ(i d)=0 whenever φi=0. The quotient chain map also commutes with boundary, giving the differential square for its Hom map. Injectivity identifies the relative differential with the restricted absolute differential.

## Depends on

- [Relative Hom cochains as the kernel of restriction](relative-hom-cochains-as-restriction-kernel.md)
- [The coboundary in simplex coordinates](singular-cochain-coboundary-face-formula.md)
- [Relative singular chains as the concrete integral quotient](../../singular-homology/integral-native-model-comparisons/integral-relative-cokernel-model.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section3.1 pp.197–200, full singular cochain definition, degree-zero computation, relative kernel/extension construction, and extension-coboundary connecting formula; exactness chases use Theorem2.16 pp.116–117 with cochain shape.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-cochain-sequence.json).
