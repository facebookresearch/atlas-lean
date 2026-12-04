# Relative cochain pullback and coefficient maps

Choose a common universe for the spaces and the abelian coefficient group $G$. Use $\mathrm{Ab}$, the lifted integer singular chain object, and the existing positive Hom cochain functor. For a pair map with ambient $f$ and subspace $g$, relative cochain pullback is $\varphi\mapsto\varphi f_\#$ in the kernel model. It preserves relative cochains and commutes with coefficient postcomposition.

## Proof sketch

The pair square gives f_#i_P=i_Qg_#, so a cochain vanishing on the target subspace stays zero on the source subspace. Associativity proves commutation with coefficient maps and the native quotient naturality identifies the same map on Hom of relative chains.

## Depends on

- [Relative Hom cochains as the kernel of restriction](relative-hom-cochains-as-restriction-kernel.md)
- [Relative kernel cochains form a subcomplex](relative-kernel-cochain-subcomplex.md)
- [Contravariant cochain pullback by a continuous map](continuous-map-cochain-pullback.md)
- [Covariant cochain maps in the coefficient group](coefficient-map-cochain-action.md)
- [Continuous maps in the integral simplex-sum model](../../singular-homology/integral-native-model-comparisons/integral-space-map-model.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section3.1 pp.197–200, full singular cochain definition, degree-zero computation, relative kernel/extension construction, and extension-coboundary connecting formula; exactness chases use Theorem2.16 pp.116–117 with cochain shape.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-cochain-sequence.json).
