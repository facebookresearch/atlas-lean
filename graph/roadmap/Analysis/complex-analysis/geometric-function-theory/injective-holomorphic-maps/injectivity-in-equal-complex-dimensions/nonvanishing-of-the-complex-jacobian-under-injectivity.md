# Injectivity forces the complex Jacobian to be nonzero in equal dimensions

Let $n\ge1$, let $U\subseteq\mathbb C^n$ be open, and let $F=(F_1,\ldots,F_n):U\to\mathbb C^n$ be holomorphic and one-to-one. At every $a\in U$,

$$J_F(a)=\det\!\left(\frac{\partial F_i}{\partial z_j}(a)\right)_{1\le i,j\le n}\ne0.$$

This is the determinant of the complex-linear derivative, not the determinant of its $2n$-dimensional real matrix. Source and target have the same complex dimension; surjectivity is not assumed.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Determinant of a linear map](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md)
- [Bijective function](../../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md): only injectivity is needed here.

## Proof depends on

- [An injective holomorphic map has nonvanishing derivative](../deriv-ne-zero-of-inj-on.md): the case of one complex variable starts the induction.
- [Inverse function theorem](../../../../calculus-in-normed-spaces/inverse-function-theorem.md): work locally in a component of $U$. If the Jacobian has a zero but is not identically zero, flatten a regular piece of its zero set to $z_n=0$; if it is identically zero no flattening is needed. A nonzero tangential derivative there, say $\partial F_1/\partial z_1$, allows $G=(F_1,z_2,\ldots,z_n)$ as local coordinates. Its derivative is complex-linear and invertible, so the real inverse has complex-linear derivative and is holomorphic.
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md): in these coordinates the injective map takes the form $(w_1,h(w))$. On the slice $w_1=0$ the last $n-1$ components form an injective map in dimension $n-1$. By induction its determinant is nonzero. The full derivative is block triangular with the same determinant, contradicting the zero determinant preserved under the coordinate changes.
- [Zero derivative within a closed interval gives a constant function](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): thus all tangential partial derivatives on the flattened hyperplane vanish. On a small ball in that hyperplane restrict the real and imaginary parts of each component to line segments: vanishing derivatives force constant values there, contradicting injectivity for $n>1$.

## Expansion

Attach the regular-point theorem for the zero set of a non-identically-zero holomorphic function in several variables (Theorem 1.6.2, p. 42), which supplies the local holomorphic graph used to flatten the critical set.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=43), version 4.5 (December 9, 2026), §1.6, Theorem 1.6.6, pp. 43–45. For the regular points of a zero set see Theorem 1.6.2 on p. 42, and for holomorphic changes of coordinates see §1.3, pp. 31–32. The [block-triangular determinant identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L753-L756 "Matrix.det_fromBlocks_zero₁₂") applies to the sliced map, not to the injectivity theorem as a whole.
