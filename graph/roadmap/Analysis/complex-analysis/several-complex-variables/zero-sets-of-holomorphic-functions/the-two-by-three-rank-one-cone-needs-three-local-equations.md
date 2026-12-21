# The two-by-three rank-at-most-one cone needs three local holomorphic equations at zero

Identify $\mathbb C^6$ with the matrices $\bigl(\begin{smallmatrix}a&b&c\\d&e&f\end{smallmatrix}\bigr)$. The set $X$ of matrices of rank less than two is the common zero set

$$ae-bd=0,\qquad af-cd=0,\qquad bf-ce=0.$$

This complex analytic subvariety has pure dimension four (codimension two). Its only singular point is the zero matrix. Here a regular point of dimension $k$ means one near which the set, after permuting the coordinates, is the graph of a holomorphic function of $k$ variables; pure dimension four means that every regular point has dimension four.

Despite the codimension, there are no two holomorphic functions on a neighborhood of the zero matrix whose common zeros agree there with $X$. This concerns the zero **set** near the origin, not just whether two functions generate its vanishing ideal.

## Depends on

- [Holomorphic Germs](../rings-of-convergent-power-series/holomorphic-germs.md): local holomorphic equations are germs of holomorphic functions at the origin, compared after shrinking their common neighborhood.
- [Zero Set](../analytic-nullstellensatz/zero-set.md): the zero set germ of a finite system consists of the common zeros of its representatives near zero.
- [A selected minor of a matrix combination](../../../../LinearAlgebra/matrix-algebra/matrix-spaces-wong-sequences-and-blow-ups/grid-reduction-preserving-a-nonzero-matrix-minor/selected-minor.md): each displayed polynomial is the determinant obtained by selecting both rows and a pair of columns. Rank is the dimension of the complex span of the columns.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the graph description of regularity uses maps complex differentiable at every point of an open coordinate neighborhood.

## Expansion

Supply a proof that no pair of holomorphic functions, even allowing equality of zero sets only, defines this determinantal germ at zero. Lebl states the obstruction without proof in Example 6.6.2.

## Related topics

- [Vanishing of the Schur complement and minimal rank on a block chart](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/rank-from-blocks-eq-card-iff.md): on a chart where a chosen entry is nonzero, the rank-one condition determines the two remaining entries in its complementary block.
- [Dimension of the tangent space to the rank-k locus](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/finrank-tangent-space.md): the fixed-rank tangent formula gives dimension four at a rank-one matrix; it does not address whether two holomorphic functions can define the germ at the zero matrix.
- [The analytic Nullstellensatz](../analytic-nullstellensatz/vanishing-ideal-zero-set-eq-radical.md): common zero germs determine radical ideals. Counting generators of the displayed minors alone does not establish the assertion about every possible pair of equations.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=189), version 4.5 (December 9, 2026), §6.6, Example 6.6.2, printed p. 189. The example states the singular-point and two-equation assertions without proof. For regular points and pure dimension see §6.5, Definitions 6.5.5 and 6.5.7, pp. 185–186.
- Pinned Mathlib: [matrix rank](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Rank.lean#L130-L135) and [two-by-two determinant](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L834-L842).
