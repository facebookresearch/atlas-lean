# Two-sided ideals of full matrix rings

Let $R$ be a ring whose multiplication need not be associative or have an identity, let $S$ be a finite index set and let $I$ be a two-sided ideal of $R$. The **entrywise matrix ideal** $M_S(I)$ is the two-sided ideal of the full matrix ring $M_S(R)$ made of the matrices all of whose entries lie in $I$.

## Idea

An ideal of the coefficient ring determines a matrix ideal by imposing the same entry condition at every position. With an identity and at least one index, this accounts for every two-sided ideal of the full matrix ring, and a single fixed position recovers the coefficient ideal. This explains the role of two-sidedness in the simplicity result and distinguishes the ring radical from a radical relative to a given ideal.

## Statements

- [Matrices whose entries lie in a two-sided ideal](entrywise-ideal.md): the definition.
- [Strict inclusion is preserved by entrywise matrix ideals](strict-inclusion.md)
- [Any fixed entry recovers the coefficient ideal](recovering-the-coefficient-ideal.md)
- [The inclusion order on two-sided ideals of a matrix ring](order-correspondence.md)
- [The Jacobson radical of an entrywise matrix ideal](relative-jacobson-radical.md)

## Related results

- [A matrix ring over a simple ring is simple](../../../modules/finite-dimensional-algebra-modules/semisimple-modules-and-centralizers/matrix-ring-over-a-simple-ring.md)
- [Simplicity of a ring and its two-sided ideals](../simple-ring.md)
- [A simple Artinian ring is a full matrix ring](../simple-artinian.md)
- [Artin–Wedderburn decomposition of a semisimple algebra](../artin-wedderburn.md)

## Sources

- [*Matrix ring*](https://encyclopediaofmath.org/index.php?title=Matrix_ring&oldid=39111), *Encyclopedia of Mathematics*, oldid 39111, two-sided ideals paragraph.
- The general statements are proved here in Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [entrywise ideals and their order correspondence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Ideal.lean#L237-L315), [relative Jacobson radicals](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Ideal.lean#L329-L361), and [matrix-ring simplicity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/SimpleRing/Matrix.lean#L19-L24).
