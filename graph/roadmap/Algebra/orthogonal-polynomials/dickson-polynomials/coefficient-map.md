# Dickson polynomials commute with coefficient maps

Let $\varphi:R\to S$ preserve the ring operations and identity between commutative rings. For every $a\in R$ and all natural numbers $k,n$, applying $\varphi$ to the coefficients of $D^{(k)}_n(X;a)$ yields $D^{(k)}_n(X;\varphi(a))$ in $S[X]$. Only the parameter and coefficients are transported; the indeterminate stays $X$.

## Remarks

- [Dickson polynomials with a kind and a parameter](recurrence.md)

## Sources

- Diego Dominici, [*Orthogonality of the Dickson polynomials of the $(k+1)$-th kind*](https://arxiv.org/pdf/2011.10673v1), arXiv:2011.10673v1 (20 November 2020), §1, p. 2, (2) and (4), for the polynomials being transported. The assertion for arbitrary coefficient homomorphisms is the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.map_dickson](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Dickson.lean#L92 "Polynomial.map_dickson").
