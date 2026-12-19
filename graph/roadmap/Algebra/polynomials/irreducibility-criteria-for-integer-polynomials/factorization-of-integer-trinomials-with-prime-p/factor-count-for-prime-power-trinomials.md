# The prime-power exponent bounds the number of irreducible factors

Let $f(X)=X^n+\epsilon_1 X^m+\epsilon_2 p^k$, where $p$ is prime, $k\ge2$, $n>m\ge1$ are integers, and each sign is $1$ or $-1$. In $\mathbb Q[X]$, write the irreducible factors with leading coefficient one. Then

$$f=g_1\cdots g_r,\qquad 1\le r\le k,$$

where the $g_i$ are pairwise distinct and nonreciprocal. In particular no factor recurs: $r$ counts the factors of the polynomial itself, not only of its square-free part. Here nonreciprocity means that for each $i$, the reversal $g_i^{\mathrm{rev}}(X)=X^{\deg g_i}g_i(1/X)$ differs from $g_i(X)$ in $\mathbb Q[X]$.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [Simple roots outside the unit circle for prime-power trinomials](simple-roots-outside-the-unit-circle.md), for separability.
- [Constant terms in a nontrivial trinomial factorization](constant-terms-of-irreducible-factors.md), for $r\ge2$. When $r=1$, the sole monic factor is $g_1=f$ and $|g_1(0)|=p^k$.
- Standard facts on polynomials over a field and on finite multisets: a nonzero polynomial is its leading coefficient times the product of its monic irreducible factors, counted with multiplicity; a separable polynomial is squarefree, so no irreducible factor repeats; if each of the $r$ absolute constant coefficients is at least $p$, their product $p^k$ is at least $p^r$; and reversing the coefficients of a monic factor gives constant coefficient one.

## Related results

- [Cohn's irreducibility criterion](../cohn-criterion.md)

## Sources

- Biswajit Koley and A. Satyanarayana Reddy, [*Irreducibility criterion for certain trinomials*](https://malayajournal.org/articles/MJM0S010028.pdf), *Malaya Journal of Matematik* S, no. 1 (2019), 116–119, DOI 10.26637/MJM0S01/0028, Theorem 1.3, p. 116, and its proof using Theorems 3.2–3.3, p. 118.
- Mathlib, [`Polynomial.reverse`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Reverse.lean#L216-L217 "Polynomial.reverse"), for coefficient reversal over $\mathbb Q$.
