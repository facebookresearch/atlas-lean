# Degree of a Chebyshev polynomial of the first kind

Let $R$ be a commutative ring that is an integral domain with $2 \neq 0$ in $R$. For every integer $n$, the [Chebyshev polynomial of the first kind](chebyshev-t.md) $T_n \in R[X]$ has degree $|n|$; its natural-number degree, which counts the zero polynomial as degree $0$, equals $|n|$.

## Sources

- Y. Saad, [*Iterative Methods for Sparse Linear Systems*](https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf), 2nd ed., SIAM, 2003, §6.11.1, p. 209: $C_k$ is the Chebyshev polynomial of the first kind of degree $k$, for real arguments and $k \ge 0$.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.Chebyshev.natDegree_T](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Chebyshev.lean#L218 "Polynomial.Chebyshev.natDegree_T").
