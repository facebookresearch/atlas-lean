# Minor equations and holomorphic charts for the two-by-three cone

Identify $\mathbb C^6$ with the matrices $M=\begin{pmatrix}a&b&c\\d&e&f\end{pmatrix}$ and put
$X=\{M:\operatorname{rank}_{\mathbb C} M\le 1\}$. Then $X$ is the complex analytic set defined by

$$ae-bd=af-cd=bf-ce=0.$$

For any choice of a pivot entry, permute rows and columns to put it in position $(1,1)$ and use the displayed letters for the permuted entries. On $a\ne 0$, the part of $X$ in this chart is exactly the graph of the holomorphic map

$$\mathbb C^*\times\mathbb C^3\longrightarrow\mathbb C^2,\qquad (a,b,c,d)\longmapsto (bd/a,cd/a)$$

in the coordinates $(e,f)$. Here $\mathbb C^*=\mathbb C\setminus\{0\}$. These six charts cover $X\setminus\{0\}$.

## Depends on

- [Rank of a matrix](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md): dimension of the complex column space.
- [A selected minor](../../../../LinearAlgebra/matrix-algebra/matrix-spaces-wong-sequences-and-blow-ups/grid-reduction-preserving-a-nonzero-matrix-minor/selected-minor.md): both rows and any two columns.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphic means complex differentiable throughout the open domain.

## Proof depends on

- [Rank as the largest order of a nonzero minor](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/rank-is-the-largest-order-of-a-nonzero-minor.md)
- [Vanishing of the Schur complement on a block chart](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/rank-from-blocks-eq-card-iff.md)
- [Pairing two derivatives](../../../calculus-in-normed-spaces/frechet-derivatives/product-valued-derivatives/derivatives-of-maps-into-products/pairing-two-derivatives.md)

## Expansion

Separate the coordinate permutations and the holomorphy of the two quotients on each pivot domain.

## Sources

- For the definition of the cone by its minors: [Jiří Lebl, *Tasty Bits of Several Complex Variables* (v4.5, §6.6, Example 6.6.2, p. 189)][lebl2026scv] (not read; unverified). The chart description is derived here.
- Pinned Mathlib: [matrix rank](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Rank.lean#L130-L135) and [two-by-two determinant](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L834-L842).

[lebl2026scv]: https://www.jirka.org/scv/scv.pdf
