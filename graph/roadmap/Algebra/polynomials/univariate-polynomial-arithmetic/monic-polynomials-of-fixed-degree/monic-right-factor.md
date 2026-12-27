# Monicity and degree of a right factor

Let $R$ be a semiring with identity, not necessarily commutative, and let $p,q\in R[X]$ be polynomials in the indeterminate $X$. The natural degree of a nonzero polynomial is the largest exponent with nonzero coefficient, and that of the zero polynomial is $0$. A polynomial is monic if the coefficient at its natural degree is $1$.

Let $m$ and $n$ be nonnegative integers. If $p$ is monic of natural degree $m$ and $pq$ is monic of natural degree $m+n$, then $q$ is monic of natural degree $n$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Polynomial.IsMonicOfDegree.of_mul_left`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/IsMonicOfDegree.lean#L107 "Polynomial.IsMonicOfDegree.of_mul_left").
