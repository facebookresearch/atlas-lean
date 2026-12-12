# Evaluating a first-kind Dickson polynomial on an inverse pair

Let $R$ be a commutative ring with identity. If $u,v\in R$ satisfy $uv=1$, then, for every natural number $n$,

$$D^{(1)}_n(u+v;1)=u^n+v^n.$$

The hypothesis specifies an inverse pair rather than just two nonzero elements.

## Remarks

- [Dickson polynomials with a kind and a parameter](recurrence.md)

## Sources

- Antonia W. Bluher, [*Permutation properties of Dickson and Chebyshev polynomials with connections to number theory*](https://arxiv.org/pdf/1707.06877v2), arXiv:1707.06877v2 (31 January 2018), §1, p. 1, the functional equation with one invertible indeterminate and its reciprocal. The pinned theorem takes any pair with product one in the coefficient ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.dickson_one_one_eval_add_inv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Dickson.lean#L121 "Polynomial.dickson_one_one_eval_add_inv").
