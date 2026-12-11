# An ordered-field test for real closedness

Let $F$ be a field with a total order compatible with field addition and multiplication. Suppose every nonnegative $a\in F$ is a square in $F$, and every odd-degree polynomial with coefficients in $F$ has a root in $F$. Then $F$ is real closed.

The hypotheses concern roots **in the given field**. The polynomial need not be irreducible or monic, and there is no assumption that the order is Archimedean or complete.

## Related results

- [Ordering of a commutative ring by a prime cone](https://github.com/facebookresearch/atlas-lean/blob/4674843b4fa1354b42b7edf45a581fac219cfae2/graph/roadmap/Algebra/ordered-algebraic-structures/ordered-rings-and-fields/orderings-of-rings-and-their-support/ring-ordering.md)

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), arXiv:2205.04211v1, Definition 1.4.4 and Remark 1.4.5, p. 13, and Definition 1.4.9, p. 14, for the formulation by the cone of squares and the odd-degree root condition.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsRealClosed.of_linearOrderedField](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IsRealClosed/Basic.lean#L63 "IsRealClosed.of_linearOrderedField").
