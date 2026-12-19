# The Chebyshev recurrence

Let $R$ be a commutative ring and $X$ the indeterminate of $R[X]$. The first-kind Chebyshev polynomials start at $T_0=1$ and $T_1=X$. Mathlib extends the recurrence backwards to negative indices, giving $T_{-m}=T_m$ for each positive integer $m$. For every integer $n$, the recurrence is $T_{n+1}=2XT_n-T_{n-1}$.

Source: Mathlib, [`Polynomial.Chebyshev.T_add_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Chebyshev.lean#L109 "Polynomial.Chebyshev.T_add_one").
