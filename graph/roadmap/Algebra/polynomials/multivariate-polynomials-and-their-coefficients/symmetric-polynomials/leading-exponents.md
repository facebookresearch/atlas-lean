# The leading exponent of a symmetric polynomial is decreasing

Let $S$ be a linearly ordered set of variables and $R$ a commutative semiring with identity.
For a nonzero symmetric polynomial $f\in R[X_i:i\in S]$, compare exponent vectors
lexicographically, giving the earliest differing index priority. Let $a:S\to\mathbb N$
be the largest exponent vector with nonzero coefficient. For the zero polynomial set
$a$ equal to the zero vector. Then $a$ is weakly decreasing: $i\leq j$ implies
$a(i)\geq a(j)$.

## Sources

- Keith Conrad, [*Symmetric Polynomials*](https://kconrad.math.uconn.edu/blurbs/galoistheory/symmfunction.pdf), PDF of August 22, 2023, §3, proof of Theorem 1.5, equation (3.3), p. 6 (nonzero polynomials in finitely many variables over a field).
- Pinned formal statement: [MvPolynomial.IsSymmetric.antitone_supDegree](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/Symmetric/FundamentalTheorem.lean#L246 "MvPolynomial.IsSymmetric.antitone_supDegree").
