# Negative eigenvalue count in the Robin parameter plane

On an interval of length $L>0$, consider the real eigenvalue problem

$$-X''=\lambda X,\qquad X'(0)=\alpha X(0),\qquad X'(L)=-\beta X(L),$$

with independent real endpoint parameters $\alpha,\beta$. An eigenfunction is a nonzero classical solution, and the derivatives at both ends use the same increasing coordinate. Put $a=1+L\alpha$ and $b=1+L\beta$. The curve $ab=1$ separates three open regions. Off this curve the number of strictly negative eigenvalues, counted with multiplicity, is

- **one** if $ab<1$;
- **zero** if $ab>1$ and $a,b>0$;
- **two** if $ab>1$ and $a,b<0$.

The counts are for the regions, not for the threshold curve itself. No symmetry between the two endpoint conditions is assumed.

## Depends on

- [Continuous derivatives up to the boundary](../../potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md): the classical modes and their derivatives have endpoint values.
- [Sobolev space $H^1(U)$](../../partial-differential-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md): the comparison of negative directions uses the real energy space $H^1(0,L)$; Robin conditions do not impose zero endpoint values on the form domain.

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): in a variational verification of the diagram, subtract the affine interpolant to the endpoint values. Its derivative is constant and the remainder $w$ has $\int_0^L w\,^{\prime}=0$, so only the nonnegative term $\int_0^L|w\,^{\prime}|^2$ remains from the remainder.
- [Sylvester's criterion](../../../LinearAlgebra/positive-definite-matrices/sylvester-s-criterion/pos-def-iff-leading-principal-minors-pos.md): on endpoint values the form, multiplied by $L$, has symmetric matrix with diagonal $a,b$ and off-diagonal entries $-1$. If $ab>1$, Sylvester’s criterion on the matrix or its negative gives the sign; if $ab<1$ its two real eigenvalues have opposite signs.

## Expansion

Attach the strict variational index criterion for this Robin energy: the number of negative eigenvalues equals the largest dimension of a subspace on which the quadratic form is negative definite (Ivrii, Appendix 4.A, Theorem 4.A.2 at threshold zero, p. 167).

## Sources

- Victor Ivrii, [*Partial Differential Equations*, APM346](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=147), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.2.2, worked Example 4.2.7, (4.2.32)–(4.2.33) and the zero-mode calculation and three-region diagram, pp. 136–137; endpoint conditions (4.2.27)–(4.2.28), p. 135. [Appendix 4.A, Theorem 4.A.2, (4.A.24)–(4.A.26), p. 167](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=177), gives the variational index criterion; the discussion on pp. 168–169 uses continuity and the equal-parameter line to distinguish the regions.
