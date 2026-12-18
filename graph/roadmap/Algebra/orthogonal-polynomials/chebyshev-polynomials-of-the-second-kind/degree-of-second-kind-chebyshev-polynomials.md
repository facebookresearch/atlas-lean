# Degree of the second-kind Chebyshev polynomials

Let $R$ be an integral domain with $2\ne 0$ in $R$. For $n\in\mathbb N$, the second-kind Chebyshev polynomial $U_n\in R[X]$, normalized by $U_0=1$, $U_1=2X$ and $U_{j+2}=2XU_{j+1}-U_j$, has natural degree $n$. Natural degree assigns zero to the zero polynomial.

## Sources

- Mathlib, [`Polynomial.Chebyshev.natDegree_U_natCast`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Chebyshev.lean#L397-L398), with [`Polynomial.Chebyshev.U`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Chebyshev.lean#L263-L268), [`Polynomial.natDegree`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L51-L52) and [`Polynomial.natDegree_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L80).
