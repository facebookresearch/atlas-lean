# An upper bound for the degree of a Hasse derivative

Let $f\in R[X]$ for a unital semiring $R$, let $k$ be a nonnegative integer, and write $D_k f$ for its Hasse derivative of order $k$. Write $\deg_{\mathbb N}$ for the natural degree, which assigns degree zero to the zero polynomial. If $d=\deg_{\mathbb N} f$, then

$$\deg_{\mathbb N}(D_k f)\leq \max(d-k,0).$$

The right-hand side is $d-k$ when $k\leq d$, and zero otherwise.

## Related results

- [Reading an individual coefficient of a Hasse derivative](../coefficients.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.natDegree_hasseDeriv_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/HasseDeriv.lean#L180 "Polynomial.natDegree_hasseDeriv_le").
