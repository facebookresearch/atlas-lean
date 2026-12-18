# The real Jacobian determinant of a holomorphic map is the squared modulus of its complex determinant

Let $U\subseteq\mathbb C^n$ be open, let $f:U\to\mathbb C^n$ be holomorphic, and let $p\in U$. Write $A=(\partial f_j/\partial z_k)(p)$ for the $n\times n$ complex Jacobian matrix. Write $B$ for the $2n\times2n$ real Jacobian matrix at $p$, using the coordinates $(x_1,y_1,\ldots,x_n,y_n)$ in both spaces, where $z_k=x_k+i y_k$. Then

$$\det_{\mathbb R} B=\left|\det_{\mathbb C} A\right|^2.$$


## Depends on

- [Jacobian matrix](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md): the real matrix differentiates the real and imaginary components with respect to the underlying real coordinates.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the complex derivative at the point is a complex-linear map.
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md): use the determinant over the indicated scalar field.

## Proof depends on

- [The Jacobian is the matrix of the derivative](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-eq-to-matrix-fderiv.md): it suffices to compare the real and complex matrices of the derivative at the point.
- [Bar Deriv Along eq zero of differentiable At](bar-deriv-along-eq-zero-of-differentiabl.md): the barred-coordinate derivatives of each holomorphic component vanish. After complexifying and passing to $(z,\bar z)$ coordinates, the derivative on $(f,\bar f)$ has diagonal blocks $A$ and $\bar A$ with both off-diagonal blocks zero.
- [Trace and determinant are invariant under semiconjugacy](../../../../LinearAlgebra/linear-maps-and-duality/similarity-invariants-of-linear-maps/trace-and-determinant/trace-eq-and-det-eq-of-semiconj.md): the same change of basis in source and target preserves the determinant. The block diagonal determinant is $\det A\,\det\bar A$, and conjugation takes $\det A$ to $\det\bar A$.

## Related topics

- [Complex Real Block](../../../../LinearAlgebra/determinants-and-matrix-identities/schur-complements-and-block-determinants/determinants-of-real-forms-of-complex-matrices/norm-sq-det-add-i-smul-eq-det-from-block.md): the real blocks are formed from the real and imaginary parts of the complex derivative.
- [Complex Block Det](../../../../LinearAlgebra/determinants-and-matrix-identities/schur-complements-and-block-determinants/determinants-of-real-forms-of-complex-matrices/det-from-blocks-neg-eq-det-add-i-smul-mu.md): the algebraic block identity gives the same product in grouped real and imaginary coordinates: take its two inputs to be $\operatorname{Re} A$ and $-\operatorname{Im} A$. It is a matrix identity, not a differentiability statement.

## Remarks

The source's claims beyond the statement above. Lebl, following Proposition 1.3.7, p. 31, interprets the nonnegative real Jacobian as preservation of complex orientation at regular points.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=31), v4.5 (December 9, 2026), §1.3, Proposition 1.3.7, the orientation observation, and the block-matrix proof, p. 31; the complex derivative matrix is introduced on pp. 30–31.
- Pinned Mathlib: [the derivative after restricting scalars](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/RestrictScalars.lean#L92-L95 "DifferentiableAt.fderiv_restrictScalars"), [determinant under restriction of scalars](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Norm/Transitivity.lean#L177-L180 "LinearMap.det_restrictScalars"), and [the complex field norm is the squared modulus](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Complex.lean#L37-L43 "Algebra.norm_complex_apply"). The latter two are algebraic results applied to the derivative; [the usual norm squared](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Norm.lean#L161-L163 "Complex.normSq_eq_norm_sq") identifies the two norm conventions. For the matrix proof, see [the determinant of a block triangular matrix](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L702-L706) and [maps of determinants](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L320-L326 "RingHom.map_det").
