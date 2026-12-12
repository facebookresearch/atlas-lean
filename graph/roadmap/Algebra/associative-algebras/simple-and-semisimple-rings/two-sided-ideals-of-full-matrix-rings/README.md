# Two-sided ideals of full matrix rings

An ideal of the coefficient ring determines a matrix ideal by imposing the same entry condition at every position. With an identity and at least one index, this accounts for every two-sided ideal of the full matrix ring. A single fixed position then recovers the coefficient ideal. This explains the role of two-sidedness in the simplicity result and distinguishes the ring radical from a radical relative to a given ideal.

## From coefficients to matrices

- [Matrices whose entries lie in a two-sided ideal](entrywise-ideal.md)
- [Strict inclusion is preserved by entrywise matrix ideals](strict-inclusion.md)

## From matrices back to coefficients

- [Any fixed entry recovers the coefficient ideal](recovering-the-coefficient-ideal.md)
- [The inclusion order on two-sided ideals of a matrix ring](order-correspondence.md)

## Radicals and simplicity

- [The Jacobson radical of an entrywise matrix ideal](relative-jacobson-radical.md)
- [Full matrix rings over simple rings are simple](matrix-simplicity.md)

## Related results

- [Simplicity of a ring and its two-sided ideals](../simple-ring.md)
- [A simple Artinian ring is a full matrix ring](../simple-artinian.md)
- [Artin–Wedderburn decomposition of a semisimple algebra](../artin-wedderburn.md)

## Sources

- [*Matrix ring*](https://encyclopediaofmath.org/index.php?title=Matrix_ring&oldid=39111), *Encyclopedia of Mathematics*, oldid 39111, two-sided ideals paragraph.
- The general statements are proved here in Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [entrywise ideals and their order correspondence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Ideal.lean#L237-L315), [relative Jacobson radicals](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Ideal.lean#L329-L361), and [matrix-ring simplicity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/SimpleRing/Matrix.lean#L19-L24).
