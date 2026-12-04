# The coboundary in simplex coordinates

Choose a common universe for the spaces and the abelian coefficient group $G$. Use $\mathrm{Ab}$, the lifted integer singular chain object, and the existing positive Hom cochain functor. Under the all-function comparison, $(d\varphi)(\sigma)=\sum_{j=0}^{n+1}(-1)^j\varphi(\sigma\circ\delta_j)$ for $\sigma:\Delta^{n+1}\to X$, and $d^2=0$.

## Proof sketch

Precompose with the alternating singular boundary, then use linearity and the checked face-coordinate comparison. The square is zero since the original boundary squares to zero.

## Depends on

- [Singular cochains are all functions on simplices](singular-cochains-as-all-simplex-functions.md)
- [The positive native Hom cochain differential](positive-hom-cochain-model.md)
- [The integral boundary in the simplex-sum model](../../singular-homology/integral-native-model-comparisons/integral-boundary-model.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section3.1 pp.197–200, full singular cochain definition, degree-zero computation, relative kernel/extension construction, and extension-coboundary connecting formula; exactness chases use Theorem2.16 pp.116–117 with cochain shape.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-cochain-sequence.json).
