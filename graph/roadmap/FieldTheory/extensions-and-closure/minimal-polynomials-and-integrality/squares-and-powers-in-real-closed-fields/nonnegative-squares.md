# Nonnegative elements are exactly the squares

Let $F$ be a real closed field equipped with a total order compatible with its field operations. For each $a\in F$,

$$0\le a\quad\Longleftrightarrow\quad \text{there exists }y\in F\text{ such that }a=y^2.$$

This asks for a single square, not merely a sum of squares. Zero is included on both sides.

## Related results

- [Pythagoras number of a field or ring](https://github.com/facebookresearch/atlas-lean/blob/9d0e435cba16cd92eb4ad2edb0335357c3f86d3b/graph/roadmap/Algebra/rings-and-fields/levels-and-pythagoras-numbers/pythagoras-number.md)

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), arXiv:2205.04211v1, Remark 1.4.5, p. 13, and Notation and Remark 1.4.7(b) and Definition 1.4.9, p. 14, identifying the nonnegative cone with the squares.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsRealClosed.nonneg_iff_isSquare](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IsRealClosed/Basic.lean#L114 "IsRealClosed.nonneg_iff_isSquare").
