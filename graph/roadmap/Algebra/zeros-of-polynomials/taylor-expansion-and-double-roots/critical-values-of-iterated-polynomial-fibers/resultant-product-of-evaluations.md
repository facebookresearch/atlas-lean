# The resultant as a product of evaluations at the roots

Let $K$ be a field, let $g\in K[X]$ have degree $n\ge0$ and leading coefficient $b\ne0$, and let $f\in K[X]$ have degree at most $m$. Write $g=b\prod_{k=1}^{n}(X-y_k)$ in $\overline K[X]$, with the roots $y_k$ repeated according to multiplicity. Then

$$\operatorname{Res}_{n,m}(g,f)=b^{m}\prod_{k=1}^{n}f(y_k).$$

The size $m$ is the one chosen for $f$, not necessarily its degree, and the leading coefficient of $g$ appears to the power $m$.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Resultant as a Sylvester determinant](../../../polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-sylvester-determinant.md)
- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closure-existence.md)

## Proof depends on

- [Coefficient maps preserve the resultant](resultant-specialization.md), to compute over $\overline K$.

## Expansion

A good expansion links pages for the resultant of a linear factor $X-y$ with $f$ (it is $f(y)$), multiplicativity of the resultant in its first argument at a fixed second size, and the scaling of the first argument by a constant. Pinned Mathlib states these as [Polynomial.resultant_X_sub_C_left](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L371 "Polynomial.resultant_X_sub_C_left"), [Polynomial.resultant_mul_left](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L577 "Polynomial.resultant_mul_left") and [Polynomial.resultant_C_mul_left](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L286 "Polynomial.resultant_C_mul_left").

## Sources

- W. Aitken, F. Hajir and C. Maire, [IMRN 2005, no. 14, 855–880](https://doi.org/10.1155/IMRN.2005.855), §3, (3.1), p. 865, for the resultant evaluated at roots.
