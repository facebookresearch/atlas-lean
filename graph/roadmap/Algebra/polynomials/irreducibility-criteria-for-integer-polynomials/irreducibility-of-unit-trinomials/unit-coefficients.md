# Integer trinomials with unit coefficients

A polynomial $f\in\mathbb Z[X]$ is a **unit trinomial** if there are nonnegative integers $k<m<n$ and signs $u,v,w\in\{-1,1\}$ such that

$$f=uX^k+vX^m+wX^n.$$

The first exponent need not be zero. The word “unit” refers to the coefficients, not to invertibility of $f$ in the polynomial ring.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.IsUnitTrinomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/UnitTrinomial.lean#L123 "Polynomial.IsUnitTrinomial").
