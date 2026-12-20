# Leading coefficient of the second-kind Chebyshev polynomials

Let $R$ be an integral domain with $2\ne 0$ in $R$. For $n\in\mathbb N$, the leading coefficient of $U_n\in R[X]$ is $2^n$, where $U_0=1$, $U_1=2X$ and $U_{j+2}=2XU_{j+1}-U_j$.

## Sources

- Mathlib, [`Polynomial.Chebyshev.leadingCoeff_U_natCast`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Chebyshev.lean#L427-L428), with [`Polynomial.Chebyshev.U`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Chebyshev.lean#L263-L268) and [`Polynomial.leadingCoeff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L55-L56).
