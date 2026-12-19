# Injectivity forces the complex Jacobian to be nonzero in equal dimensions

Let $n\ge1$, let $U\subseteq\mathbb C^n$ be open, and let $F=(F_1,\ldots,F_n):U\to\mathbb C^n$ be holomorphic and one-to-one. At every $a\in U$,

$$J_F(a)=\det\!\left(\frac{\partial F_i}{\partial z_j}(a)\right)_{1\le i,j\le n}\ne0.$$

This is the determinant of the complex-linear derivative, not the determinant of its $2n$-dimensional real matrix. Source and target have the same complex dimension; surjectivity is not assumed.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Determinant of a linear map](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md)
- [Bijective function](../../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md): only injectivity is needed here.
- [Slice zeros fill the auxiliary holomorphic graph](../../../several-complex-variables/zero-sets-of-holomorphic-functions/slice-zeros-fill-the-auxiliary-holomorphic-graph.md): in the induction step, identify a piece of the critical set with the graph of an auxiliary equation.

## Proof depends on

- [Holomorphic maps of several complex variables are analytic](../../../several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-of-differentiable-on.md): evaluate the analytic first derivative of each component on the coordinate vectors. The entries are holomorphic, hence so is their determinant $J_F$ by the finite sum and product formula.
- [An injective holomorphic map has nonvanishing derivative](../deriv-ne-zero-of-inj-on.md): the base case in dimension one.
- [The complement of the zero set is dense](../../../several-complex-variables/zero-sets-of-holomorphic-functions/subset-closure-set-of-ne-zero.md): work in a connected neighborhood where the Jacobian is not identically zero to exclude a zero germ.
- [Total order of a holomorphic germ from its partial derivatives](../../../several-complex-variables/holomorphic-functions-of-several-variables-are-a/total-order-of-a-holomorphic-germ-from-its-partial-derivatives.md): select the order of the first nonvanishing partial on the critical set.
- [A holomorphic zero set as a graph in prescribed coordinates](../../../several-complex-variables/zero-sets-of-holomorphic-functions/a-holomorphic-zero-set-as-a-graph-in-prescribed-coordinates.md): form a graph for the auxiliary equation at the chosen point.
- [Holomorphic functions of several variables are smooth](../../../several-complex-variables/regularity-of-holomorphic-functions-of-several-v/cont-diff-on-infty-of-differentiable-on.md): applied componentwise, this gives a real $C^1$ coordinate map on the underlying open subset of $\mathbb R^{2n}$.
- [Inverse function theorem](../../../../calculus-in-normed-spaces/inverse-function-theorem.md): use a component of $F$ with a nonzero tangential partial as one of the local coordinates. The inverse derivative at every image point is the inverse of a complex-linear isomorphism, so it too is complex-linear. The real Fréchet remainder estimate is unchanged over $\mathbb C$, giving a holomorphic local inverse.
- [Fréchet derivative of a composition](../../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md): track the critical determinant under the two local changes of variables.
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md): compare the block triangular determinant with the determinant on the slice of dimension $n-1$.
- [Zero derivative within a closed interval gives a constant function](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): apply to real and imaginary parts along segments in the flattened hyperplane.

## Expansion

For $n>1$, work in the component containing a critical point. When $J_F$ is not identically zero there, attach the choice of a lower-order derivative vanishing on its zero set with a nonzero first partial somewhere on that set. Use the slice result to identify and flatten a local graph of zeros. If $J_F$ vanishes identically, start directly with a coordinate hyperplane. Complete the induction by ruling out a nonzero tangential partial at any point of that hyperplane.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=15), version 4.5 (December 9, 2026), §1.1, Proposition 1.1.3, p. 15, for real smoothness and holomorphicity of each complex partial derivative. Apply the proposition repeatedly for mixed partials.
- Mathlib, [`AnalyticOnNhd.iteratedFDeriv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Analytic.lean#L285-L288) for analyticity of the iterated derivative.
- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=43), version 4.5 (December 9, 2026), §1.6, Theorem 1.6.6, pp. 43–45. For the regular points of a zero set see [Theorem 1.6.2 on p. 42](https://www.jirka.org/scv/scv.pdf#page=42), and for holomorphic changes of coordinates see §1.3, Propositions 1.3.6–1.3.7 and Theorem 1.3.8, pp. 31–32.
- Mathlib: the [block-triangular determinant identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L753-L756 "Matrix.det_fromBlocks_zero₁₂") applies to the sliced map, not to the injectivity theorem as a whole. The [determinant of a product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L140-L169 "Matrix.det_mul") is used with the chain rule.
