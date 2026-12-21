# The discriminant of a polynomial with any nonzero leading coefficient

Let $K$ be a field and $f\in K[X]$ a polynomial of degree $m\ge1$ with leading coefficient $c\ne0$ and formal derivative $f'$. Its discriminant is

$$\operatorname{disc}_X(f)=(-1)^{m(m-1)/2}\,c^{-1}\operatorname{Res}_{m,m-1}(f,f'),$$

where $\operatorname{Res}_{m,m-1}$ is the Sylvester resultant with sizes $m$ and $m-1$. The sizes are fixed by the degree of $f$, even when $f'$ has smaller degree. The polynomial $f$ need not be monic. If $f$ splits over $\overline K$ with roots $x_1,\ldots,x_m$, repeated according to multiplicity, this is the convention $\operatorname{disc}_X(f)=c^{2m-2}\prod_{i<j}(x_i-x_j)^2$.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Resultant as a Sylvester determinant](../../../polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-sylvester-determinant.md)
- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)

## Proof depends on

None; this is a definition.

## Expansion

Define the discriminant from the resultant of a polynomial and its derivative, with the sign and the leading-coefficient factor of Aitken–Hajir–Maire, (3.1)–(3.2), p. 865. Pinned Mathlib's [Polynomial.discr](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L934 "Polynomial.discr") and [Polynomial.resultant_deriv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L977 "Polynomial.resultant_deriv") give the same value for degree at least one over a field.

## Sources

- W. Aitken, F. Hajir and C. Maire, [IMRN 2005, no. 14, 855–880](https://doi.org/10.1155/IMRN.2005.855), §3, (3.1)–(3.2), p. 865, for the resultant and discriminant conventions.
