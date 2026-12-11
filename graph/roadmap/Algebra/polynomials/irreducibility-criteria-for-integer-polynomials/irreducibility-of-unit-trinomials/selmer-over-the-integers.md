# Irreducibility of the Selmer family over the integers

If $n$ is a nonnegative integer other than $1$, then $X^n-X-1$ is irreducible in $\mathbb Z[X]$. For $n\geq2$ this is a three-term polynomial. At $n=0$ the expression is $-X$; the excluded value $n=1$ gives the unit $-1$.

## Related results

- [An irreducibility test using common complex roots with the mirror](common-complex-roots.md)
- [Smyth's polynomial](../../../../NumberTheory/heights-mahler-measure/lehmer-s-mahler-measure-problem/smyth-polynomial.md)

## Sources

- Keith Conrad, [*Irreducibility of $x^n-x-1$*](https://kconrad.math.uconn.edu/blurbs/ringtheory/irredselmerpoly.pdf), PDF dated 10 August 2026, §2, Steps 1–3, pp. 2–3, for the reciprocal and integer factorization argument in degrees $n\geq2$. The endpoint $n=0$ is covered by the pinned integer theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.X_pow_sub_X_sub_one_irreducible](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Selmer.lean#L49 "Polynomial.X_pow_sub_X_sub_one_irreducible").
