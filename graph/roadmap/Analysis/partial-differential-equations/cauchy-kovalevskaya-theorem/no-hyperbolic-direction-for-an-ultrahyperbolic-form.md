# No hyperbolic time direction for an ultrahyperbolic principal form

Let $A$ be the real symmetric matrix of the constant second-order coefficients of a scalar linear PDE in $n\ge4$ independent variables. Its principal polynomial is $Q(\xi)=\xi^{\mathsf T}A\xi$. Suppose $A$ has at least two positive eigenvalues and at least two negative eigenvalues, counted with multiplicity. Such a principal part is called *ultrahyperbolic*, not hyperbolic.

Here hyperbolicity in a candidate time covector $e$ would require $Q(e)\ne0$ and only real roots of $t\mapsto Q(\xi+te)$ for every real covector $\xi$. No choice of $e$ satisfies these conditions. The obstruction is in the highest-order part and is unchanged by an invertible real linear change of independent variables.

## Depends on

- [Quadratic form of a real square matrix](../../../LinearAlgebra/bilinear-and-quadratic-forms/quadratic-forms-of-real-matrices-under-congruenc/quad-form.md): the principal polynomial evaluates the real symmetric coefficient matrix on a covector.
- [Model space $\mathbb{R}^d$ of the Cauchy–Kovalevskaya problem](e.md): the space of independent variables is finite-dimensional and real; in linear coordinates its covectors are real tuples.

## Proof depends on

- [Diagonalization of quadratic forms](../../../LinearAlgebra/bilinear-and-quadratic-forms/diagonalization-of-quadratic-forms.md): pass to a basis in which the quadratic form is a sum of weighted squares.
- [Sylvester's law of inertia](../../../LinearAlgebra/bilinear-and-quadratic-forms/sylvester-s-law-of-inertia/sylvester-law-of-inertia.md): the counts of positive and negative weights agree with the original sign counts and survive further congruences. Use the coordinate subspace spanned by weights of the same sign as $Q(e)$.
- [Rank–nullity theorem](../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md): on that subspace, of dimension at least two, the single equation $\xi^{\mathsf T}Ae=0$ leaves a nonzero $\xi$. Now $Q(\xi+te)=Q(\xi)+t^2Q(e)$, with both nonzero coefficients of the same sign. This polynomial has no real root.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=33), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 1.B, §1.B.1, last paragraph on printed p. 23: the classification with at least two eigenvalues of each sign and its distinction from the wave type. The real-root test gives an independent algebraic verification of that distinction.
