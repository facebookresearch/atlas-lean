# Definition of the Chebyshev polynomials of the second kind

Let $R$ be a commutative ring with identity and let $X$ be an indeterminate.
The Chebyshev polynomials of the second kind $U_j\in R[X]$, indexed by
$j\in\mathbb Z$, have initial values $U_0=1$ and $U_1=2X$. For every
nonnegative integer $k$ the forward and backward recurrences are

$$
U_{k+2}=2XU_{k+1}-U_k,\qquad U_{-k-1}=2XU_{-k}-U_{1-k}.
$$

## Sources

- Mathlib, [`Polynomial.Chebyshev.U`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Chebyshev.lean#L263 "Polynomial.Chebyshev.U").
