# A degree bound in one variable for a finite product

Let $R$ be a commutative semiring with identity, $\sigma$ any set of variables, $T$ a finite index set and $P_j\in R[X_s:s\in\sigma]$ for $j\in T$. For every $s\in\sigma$,

$$
\deg_{X_s}\left(\prod_{j\in T}P_j\right)\le\sum_{j\in T}\deg_{X_s}P_j.
$$

The degree in $X_s$ of the zero polynomial is $0$. For empty $T$ the product is $1$ and the sum is $0$.

## Sources

- Mathlib, [`MvPolynomial.degreeOf_prod_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Degrees.lean#L311-L312), `Mathlib.Algebra.MvPolynomial.Degrees`, revision `fc4f59e577fe`.
