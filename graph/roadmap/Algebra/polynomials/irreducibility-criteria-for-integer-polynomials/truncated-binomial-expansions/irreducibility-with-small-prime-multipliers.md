# Irreducibility with small prime divisors in the multipliers

Let $k,n$ be positive integers with $8\le 2k\le n<(k+1)^3$ and $(n,k)\notin \{(8,4),(10,5),(12,6),(16,8)\}$. Take nonzero integers $a_0,\ldots,a_k$ such that every prime divisor of each $|a_j|$ is at most $k$. Write

$$
F_{n,k}(X)=\sum_{j=0}^k a_j(-1)^{k-j}\binom nj\binom{n-j-1}{k-j}X^j.
$$

Then $F_{n,k}$ is irreducible in $\mathbb Q[X]$. The four excluded pairs are not assertions of reducibility.

## Depends on

- [Integer multipliers for the translated coefficients](scaled-coefficients-of-the-translated-truncation.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [Factor degrees at a prime dividing the upper endpoint](endpoint-prime-factor-degrees.md)
- [Interior prime slopes and local factor degrees](interior-prime-slopes-and-factor-degrees.md)
- [Terms with only small prime factors in a consecutive block](smooth-terms-in-a-consecutive-block.md)
- [Five terms with large prime divisors](five-terms-with-large-prime-divisors.md)
- [Two terms with odd valuation at large primes](two-terms-with-odd-large-prime-valuation.md)
- [Coefficients of the translated binomial truncation](coefficients-after-subtracting-one.md)
- [Two simple prime divisors at noncomplementary indices](two-simple-prime-divisors-at-interior-indices.md)
- [An interior prime divisor excludes small factor degrees](excluding-small-degrees-by-an-interior-prime.md)

## Expansion

Split §4 at $n=(k+1)^2$. For the lower range, record the count of large prime divisors and the exceptional cases of Lemmas 4.1–4.2. For the upper range, distinguish a factor of degree below $k/2$ from two factors of degree $k/2$. Record the finite checks in Tables 1–3 and the endpoint Eisenstein tests at $n$ and $n-k$.

For $k=4$ and $n\in\{50,98,100\}$, the degree-two test is a separate step from Claim 1. Check Proposition 2.2(iii) at $(n,\ell,p)=(50,3,47),(98,1,97),(100,1,11)$, keeping the interior index distinct from $2$.

## Sources

- S. K. Khanduja, R. Khassa and S. Laishram, [*Some irreducibility results for truncated binomial expansions*](https://doi.org/10.1016/j.jnt.2010.08.004), *Journal of Number Theory* **131** (2011), no. 2, 300–308 (not read; unverified). In the [arXiv version read](https://arxiv.org/pdf/1306.0758v1), 4 June 2013, §1, (1)–(2) and Theorem 1.2, p. 2; §§2–4, pp. 3–11, especially Cases I and II on pp. 8–9 and Tables 1–3.
