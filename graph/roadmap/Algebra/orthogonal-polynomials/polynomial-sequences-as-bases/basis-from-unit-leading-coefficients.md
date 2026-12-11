# A polynomial basis with one member of every degree

Let $R$ be a nontrivial unital ring in which a nonzero factor can be cancelled on either side of a product. Multiplication in $R$ need not be commutative. Let $(P_n)_{n\ge0}$ be polynomials in a central indeterminate over $R$, with $\deg(P_n)=n$. Assume in addition that the leading coefficient of each $P_n$ is a unit in $R$. The sequence $(P_n)$ gives a basis indexed by $\mathbb N$ for the left $R$-module $R[X]$. Equivalently, for each $f\in R[X]$ there is exactly one finitely supported coefficient family $(r_i)_{i\in\mathbb N}$ such that

$$f=\sum_{i\in\mathbb N}r_iP_i.$$

The coefficients are on the left of the polynomials. There is no assumption of orthogonality or of a three-term recurrence.

## Related results

- [Monicity of the probabilists’ Hermite polynomials](https://github.com/facebookresearch/atlas-lean/blob/51076c7944ebed2c64a1246dc7581b2dbad09f6f/graph/roadmap/Algebra/orthogonal-polynomials/hermite-polynomials-and-gaussian-derivatives/monicity.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.Sequence.basis](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Sequence.lean#L198 "Polynomial.Sequence.basis").
