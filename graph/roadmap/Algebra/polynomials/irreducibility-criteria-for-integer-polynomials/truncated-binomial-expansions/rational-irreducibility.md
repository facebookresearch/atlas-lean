# Irreducibility of a truncated binomial expansion

Let $k$ and $n$ be positive integers with $2k\le n<(k+1)^3$. Keep the terms of degrees $0$ through $k$ in the binomial expansion of $(1+x)^n$:

$$
P_{n,k}(x)=\sum_{j=0}^{k}\binom{n}{j}x^j.
$$

Then $P_{n,k}$ is irreducible in $\mathbb Q[x]$: it is not a product of two rational polynomials of positive degree.

## Depends on

- The ordinary binomial coefficients (`Nat.choose`), for the coefficients of the expansion in §1, p. 1 of the cited manuscript.
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md) and [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md), applied to $\mathbb Q[x]$ with its usual multiplication.

## Proof depends on

- Khanduja–Khassa–Laishram, §1, equations (1)–(2) and Theorem 1.2, p. 2: translation by $x\mapsto x-1$ preserves irreducibility, and taking all coefficient multipliers equal to one gives the translated truncation to which their auxiliary criterion applies.
- Khanduja–Khassa–Laishram, §§2–4, pp. 3–11: the auxiliary criterion uses Newton polygons for the valuations of the translated coefficients and primes dividing terms of a product of consecutive integers to exclude possible factor degrees.
- Khanduja–Khassa–Laishram, §5, p. 11: the finite checks for $1\le k\le 3$ in the stated range and for $(n,k)=(8,4),(10,5),(12,6),(16,8)$ complete the proof for the original coefficients.

## Expansion

State the result for the finite sum with its coefficients mapped to the rationals. Keep the inclusive lower bound and strict upper bound when separating the auxiliary criterion from the finite checks.

## Related results

- [Dumas irreducibility criterion](../irreducible-of-dumas-padic-criterion.md), a criterion based on a single segment of a valuation polygon rather than on the binomial form of the coefficients.

## Sources

- Sudesh K. Khanduja, Ramneek Khassa and Shanta Laishram, [*Some irreducibility results for truncated binomial expansions*](https://doi.org/10.1016/j.jnt.2010.08.004), *Journal of Number Theory* **131** (2011), no. 2, 300–308. Locators refer to [arXiv:1306.0758v1](https://arxiv.org/abs/1306.0758v1): definition in §1, p. 1; Theorem 1.1, p. 2; proof in §5, p. 11, using Theorem 1.2.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Nat.choose`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Basic.lean#L51), for the binomial coefficient.
