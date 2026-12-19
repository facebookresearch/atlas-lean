# Dickson polynomials with a kind and a parameter

Fix a commutative ring $R$ with identity, a natural number $k$ and an element $a\in R$. Write $D^{(k)}_n(X;a)$ for the member of index $n$ in the sequence in $R[X]$ determined by

$$
D^{(k)}_0(X;a)=3-k,\qquad D^{(k)}_1(X;a)=X,
$$
$$
D^{(k)}_{n+2}(X;a)=X D^{(k)}_{n+1}(X;a)-aD^{(k)}_n(X;a)\qquad(n\geq0).
$$

The initial constant is the difference in $R$, not truncated subtraction of natural numbers. The first kind has $k=1$ and the second kind has $k=2$.

## Remarks

- [Modified Chebyshev base polynomials of the second kind](../chebyshev-polynomials-of-the-second-kind/p.md)

## Sources

- Diego Dominici, [*Orthogonality of the Dickson polynomials of the $(k+1)$-th kind*](https://arxiv.org/pdf/2011.10673v1), arXiv:2011.10673v1 (20 November 2020), §1, p. 2, (2) and (4), for the initial conditions and recurrence. Dominici labels kind $j+1$ by the subscript $j$, giving initial constant $2-j$. The pinned definition uses the kind itself as a natural index, including zero, over any commutative ring with identity.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.dickson](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Dickson.lean#L64 "Polynomial.dickson").
