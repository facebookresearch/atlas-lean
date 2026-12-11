# The first-kind Dickson polynomial of prime index in matching characteristic

Let $p$ be a prime and let $R$ be a commutative ring with identity of characteristic $p$. At parameter $1\in R$ the first-kind polynomial of index $p$ satisfies

$$D^{(1)}_p(X;1)=X^p\quad\text{in }R[X].$$

This is equality of polynomials, including when $p=2$, not just equality of the functions they induce on $R$.

## Remarks

- [Dickson polynomials with a kind and a parameter](recurrence.md)

## Sources

- Mark Giesbrecht, [*Some Results on the Functional Decomposition of Polynomials*](https://arxiv.org/pdf/1004.5433v1), 1988 thesis, arXiv:1004.5433v1, Theorem 1.13, p. 27, for the corresponding classical Chebyshev identity over fields of odd characteristic.
- Antonia W. Bluher, [*Permutation properties of Dickson and Chebyshev polynomials with connections to number theory*](https://arxiv.org/pdf/1707.06877v2), arXiv:1707.06877v2 (31 January 2018), §9, p. 22, (44), for the first-kind normalization. The pinned Dickson identity includes characteristic two and does not require a field.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.dickson_one_one_charP](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Dickson.lean#L268 "Polynomial.dickson_one_one_charP").
