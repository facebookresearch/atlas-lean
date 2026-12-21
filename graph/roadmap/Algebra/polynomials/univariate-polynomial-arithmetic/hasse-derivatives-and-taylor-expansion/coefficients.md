# Reading an individual coefficient of a Hasse derivative

Let $f\in R[X]$ for a unital semiring $R$, and let $n,k$ be nonnegative integers. Write $[X^i]f$ for the coefficient of $X^i$, including zero at indices outside the support. Then

$$
[X^n](D_k f)=\binom{n+k}{k}\,[X^{n+k}]f.
$$

Here $D_k$ denotes Hasse differentiation of order $k$, and the natural-number factor is read in $R$.

## Sources

- Felix Fontein, [*The Hasse derivative*](https://math.fontein.de/2009/08/12/the-hasse-derivative/), 12 August 2009, Definition, for the defining polynomial sum over a unital ring. The individual-coefficient identity is obtained here by reindexing that sum; its semiring form is the pinned Mathlib result. (not read; unverified)
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.hasseDeriv_coeff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/HasseDeriv.lean#L67 "Polynomial.hasseDeriv_coeff").
