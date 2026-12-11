# A homomorphism from a simple ring is injective unless its target is trivial

Let $R$ be a simple ring with identity and $S$ a semiring with identity. Multiplication need not be associative in either one. For any homomorphism $f:R\to S$ preserving zero, one, addition and multiplication, either $f$ is injective or $S$ has just one element.

Here simplicity means that the zero ideal and the whole ring are distinct and are the only two-sided ideals of $R$. The target is not assumed to have additive inverses.

## Related results

- [Simplicity of a ring and its two-sided ideals](simple-ring.md)
- [Full matrix rings over simple rings are simple](https://github.com/facebookresearch/atlas-lean/blob/d14f087f884d8807995fc99bcd4a956de35a4dc7/graph/roadmap/Algebra/associative-algebras/simple-and-semisimple-rings/two-sided-ideals-of-full-matrix-rings/matrix-simplicity.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsSimpleRing.injective_ringHom_or_subsingleton_codomain](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/SimpleRing/Basic.lean#L57 "IsSimpleRing.injective_ringHom_or_subsingleton_codomain").
