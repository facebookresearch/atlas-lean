# Relative degree-zero cohomology in point coordinates

Choose a common universe for the spaces and the abelian coefficient group $G$. Use $\mathrm{Ab}$, the lifted integer singular chain object, and the existing positive Hom cochain functor. $H^0(X,A;G)$ is canonically the group of arbitrary functions $X\to G$ vanishing on $A$ and equal at both endpoints of every continuous singular one-simplex, with pointwise addition. These are the functions constant along paths and zero on components meeting $A$.

## Proof sketch

The relative kernel in degree zero means zero on subspace points. Cocycles have zero endpoint difference on all one-simplices, by the degree-zero formula. No incoming boundary is present, so the cocycle subgroup itself is H0. The affine parametrization t↦(1−t,t) of the standard one-simplex identifies these endpoint conditions with path constancy.

## Depends on

- [Degree-zero cochains as arbitrary point functions](degree-zero-cochains-as-point-functions.md)
- [Relative Hom cochains as the kernel of restriction](relative-hom-cochains-as-restriction-kernel.md)
- [Native cochain cohomology as cocycles modulo coboundaries](native-cochain-cohomology-cocycle-quotient.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section3.1 pp.197–200, full singular cochain definition, degree-zero computation, relative kernel/extension construction, and extension-coboundary connecting formula; exactness chases use Theorem2.16 pp.116–117 with cochain shape.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-cochain-sequence.json).
