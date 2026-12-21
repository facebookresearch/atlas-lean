# A splitting-field model over the prime field

Let $p$ be prime, $n$ a natural number and $X$ an indeterminate. The chosen Galois field is the splitting field of $X^{p^n}-X$ over the prime field $\mathbb F_p=\mathbb Z/p\mathbb Z$. In Mathlib’s [splitting-field definition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/SplittingField/IsSplittingField.lean#L47 "Polynomial.IsSplittingField"), the polynomial splits in the field and its `rootSet` generates the field over $\mathbb F_p$. When $n=0$, the polynomial is $X^{p^0}-X=X-X=0$. It vanishes at every element, but [`Polynomial.rootSet` for the zero polynomial is empty](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L610 "Polynomial.rootSet_zero"): no roots are adjoined in this case. The definition does not assert a cardinality of $p^n$ when $n=0$. The chosen splitting field is taken in the lowest type universe.

## Idea

For $n=1$ the polynomial is $X^p-X$. The same construction for general $n$ starts from a polynomial specified by $p$ and $n$, without choosing one irreducible polynomial of degree $n$. For the size of this model when the exponent is positive, see [the cardinality theorem](../../finite-field-existence.md).

## Statements

- [Defining a Galois field by a splitting polynomial](defining-a-galois-field-by-a-splitting-polynomia.md) — `GaloisField`.
