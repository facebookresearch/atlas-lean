# The positive native Hom cochain differential

For a nonnegative chain complex $K$ in a preadditive category and coefficient $G$, the existing Hom cochain functor has $D^n=\operatorname{Hom}(K_n,G)$ and $d^n\varphi=\varphi d_{n+1}$. Chain maps act by precomposition and coefficient maps by postcomposition.

## Proof sketch

Unwrap the native opposite complex: its differential is the opposite of K.d_(n+1,n), without a graded sign. Mapping through additive Yoneda precomposes with that morphism. The native map and bifunctor definitions give the two variance formulas.

## Depends on

- [Hom Cochain Complex Functor](../../../../../CategoryTheory/homological-algebra/contravariant-hom-cochains-of-natural-index-chai/hom-cochain-complex-functor.md)
- [Hom Cochain Complex Bifunctor](../../../../../CategoryTheory/homological-algebra/contravariant-hom-cochains-of-natural-index-chai/hom-cochain-complex-bifunctor.md)

## Proof depends on

- [Opposite complexes reverse their differentials](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/opposite-complexes-and-duality/native-complex-opposites/opposite-complex-functor.md)
- [The additive Hom presheaf](../../../../../CategoryTheory/additive-and-abelian-categories/additive-yoneda-embedding/abelian-hom-presheaf/additive-hom-presheaf.md)
- [Mapping a complex through a zero-preserving functor](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/additivity-and-linearity-of-homology/native-prolongation/map-complexes-by-a-functor.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section3.1 pp.197–200, full singular cochain definition, degree-zero computation, relative kernel/extension construction, and extension-coboundary connecting formula; exactness chases use Theorem2.16 pp.116–117 with cochain shape.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-cochain-sequence.json).
