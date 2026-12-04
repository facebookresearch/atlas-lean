# The cochain complex encoding the full cohomology sequence

Choose a common universe for the spaces and the abelian coefficient group $G$. Use $\mathrm{Ab}$, the lifted integer singular chain object, and the existing positive Hom cochain functor. Using native cohomology objects, set $E^{3n}=H^n(X,A;G)$, $E^{3n+1}=H^n(X;G)$ and $E^{3n+2}=H^n(A;G)$. Its differential is $j^*$, $i^*$ and the native boundary in succession. The incoming degree-zero map is zero. These formulas define a nonnegative cochain complex, contravariant in pairs and covariant in $G$.

## Construction

Unique remainder modulo3 defines every object and differential. The short complex gives i^*j^*=0; comp_δ and δ_comp give the other two possible successive zero composites. Native Hom cochain and coefficient maps, together with both boundary naturality squares, give the complex maps. Identity and composition hold componentwise.

## Depends on

- [The native contravariant pair cochain family](native-pair-hom-cochain-family.md)
- [The native cochain short exact sequence in kernel coordinates](relative-cochain-short-exact-kernel-comparison.md)
- [The positive native cohomological connecting formula](native-cohomology-boundary-positive-formula.md)
- [Contravariant pair naturality of the cohomology boundary](cohomology-boundary-pair-naturality.md)
- [Coefficient naturality of the cohomology boundary](cohomology-boundary-coefficient-naturality.md)
- [Chain complexes of abelian groups](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/canonical-cycles-image-and-homology-sequences/chain-complex-methods/chain-complex.md)

## Proof depends on

- [The connecting map kills quotient images](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-of-short-exact-complexes/connecting-morphism-construction/quotient-homology-then-boundary-zero.md)
- [The inclusion kills connecting images](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-of-short-exact-complexes/connecting-morphism-construction/boundary-then-inclusion-homology-zero.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section3.1 pp.197–200, full singular cochain definition, degree-zero computation, relative kernel/extension construction, and extension-coboundary connecting formula; exactness chases use Theorem2.16 pp.116–117 with cochain shape.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-cochain-sequence.json).
