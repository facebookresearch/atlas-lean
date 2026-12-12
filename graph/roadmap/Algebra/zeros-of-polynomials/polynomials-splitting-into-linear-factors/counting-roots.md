# Root count with multiplicity detects splitting

For a polynomial $f$ over a commutative integral domain $R$, count the roots in $R$ with multiplicity. The count is equal to the natural degree of $f$ if and only if $f$ splits over $R$.

Here the natural degree of zero is $0$, and the multiset counted for the zero polynomial is empty. The criterion does not count distinct roots or roots in a larger field.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), §1.7, p. 10, and p. 31, equation (4), for the field root bound and the sum of multiplicities in a linear factorization. The integral-domain equivalence uses natural degree even for $f=0$.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.splits_iff_card_roots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Splits.lean#L379 "Polynomial.splits_iff_card_roots").
