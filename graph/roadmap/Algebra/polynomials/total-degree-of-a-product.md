# A total degree bound for a finite product

Let $R$ be a commutative semiring with identity, $\sigma$ any set of variables, $T$ a finite index set and $P_j\in R[X_s:s\in\sigma]$ for $j\in T$. The total degree, taken to be zero for the zero polynomial, satisfies

$$
\deg\left(\prod_{j\in T} P_j\right)\le\sum_{j\in T}\deg P_j.
$$

For empty $T$ the product is $1$ and the sum is $0$.

## Sources

- Mathlib, [`MvPolynomial.totalDegree_finsetProd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Degrees.lean#L540-L541), `Mathlib.Algebra.MvPolynomial.Degrees`, revision `fc4f59e577fe`.
