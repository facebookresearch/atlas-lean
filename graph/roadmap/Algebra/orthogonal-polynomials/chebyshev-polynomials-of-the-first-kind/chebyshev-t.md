# Chebyshev polynomial of the first kind

Let $R$ be a commutative ring. The Chebyshev polynomials of the first kind are the polynomials $T_n \in R[X]$, one for each integer $n$, given by $T_0 = 1$, $T_1 = X$ and, for every natural number $n$,

$$T_{n+2} = 2X\,T_{n+1} - T_n, \qquad T_{-(n+1)} = 2X\,T_{-n} - T_{-n+1}.$$

The second recurrence extends the family to negative indices.

## Sources

- Y. Saad, [*Iterative Methods for Sparse Linear Systems*](https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf), 2nd ed., SIAM, 2003, §6.11.1, p. 209: the Chebyshev polynomial $C_k$ of degree $k \ge 0$ on $[-1, 1]$, with $C_0 = 1$, $C_1 = t$ and the three-term recurrence.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.Chebyshev.T](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Chebyshev.lean#L67 "Polynomial.Chebyshev.T").
