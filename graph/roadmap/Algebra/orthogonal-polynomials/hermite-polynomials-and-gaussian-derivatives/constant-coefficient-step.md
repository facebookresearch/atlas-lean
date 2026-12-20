# The constant coefficient in the next Hermite polynomial

For $n,k\in\mathbb N$ put $a_{n,k}=[X^k]\mathrm{He}_n$, where $\mathrm{He}_n$ is the probabilists’ Hermite polynomial over $\mathbb Z$. For every $n$, the constant term at the next step is

$$a_{n+1,0}=-a_{n,1}.$$

The coefficient on the right belongs to the preceding polynomial, not the next one.

## Remarks

- [The probabilists’ Hermite polynomials](probabilists-hermite.md)

## Sources

- Keith Y. Patarroyo, [*A digression on Hermite polynomials*](https://arxiv.org/pdf/1901.01648v1), arXiv:1901.01648v1 (7 January 2019), §2.1, p. 6, Lemma 3 and its proof, for the polynomial recurrence. The pinned declaration expresses its constant-coefficient step.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.coeff_hermite_succ_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Hermite/Basic.lean#L74 "Polynomial.coeff_hermite_succ_zero").
