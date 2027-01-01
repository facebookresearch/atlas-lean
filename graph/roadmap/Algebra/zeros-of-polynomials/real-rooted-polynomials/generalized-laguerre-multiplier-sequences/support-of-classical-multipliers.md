# No internal gap in a classical multiplier sequence

Let $(t_n)_{n\ge0}$ be a real sequence. Suppose the real-linear map on $\mathbb R[x]$ that sends $x^n$ to $t_n x^n$ for every $n\ge0$ preserves real-rootedness, allowing zero output. For any integers $0\le i<j<k$, if $t_i\ne0$ and $t_k\ne0$, then $t_j\ne0$. No sign condition or nonzero initial term is required.

## Depends on

- [Preservation of real zeros by a linear operator](preserving-real-zeros.md)

## Proof depends on

- [Pólya–Schur characterization of multiplier sequences](../../../../Combinatorics/symmetric-functions-q-analogues/minuscule-polynomials-of-type-a/multiplier-sequence-iff.md), for the nonnegative weights $t_n^2$ of the composite map.
- [Products of log-concave polynomials](../../../../Combinatorics/symmetric-functions-q-analogues/unimodal-and-log-concave-sequences/log-concave-mul.md), for preservation of the absence of internal zeros when multiplying the linear factors of the finite test polynomial.

## Sources

- Petter Brändén and Elin Ottergren, [*A characterization of multiplier sequences for generalized Laguerre bases*](https://arxiv.org/pdf/1210.7151v2), arXiv:1210.7151v2 (20 April 2013), Lemma 2.4(2), p. 4, and the comment after part (3), p. 5. The [arXiv listing](https://arxiv.org/abs/1210.7151v2) (read 19 December 2026) identifies this revision as accepted for *Constructive Approximation*. Journal edition: [*Constructive Approximation* **39** (2014), no. 3, 585–596](https://doi.org/10.1007/s00365-013-9204-4) (not read; unverified).
- Mathlib, [`Polynomial.Splits.eq_prod_roots`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Splits.lean#L299-L305), for factorization with multiplicities, not the support conclusion.
