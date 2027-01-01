# A tail bound for the Eisenstein sieve weights

Let $d\ge2$ and $k\ge1$ be integers. For each positive integer $s$ put

$$
w(s)=\frac{\mu(s)\varphi(s)^k}{s^{d+k}},
$$

where $\mu$ is the Möbius function and $\varphi$ is Euler's totient. The real
series $\sum_{s\ge1} w(s)$ converges absolutely. For every integer $H\ge1$,

$$
\sum_{s>H}|w(s)|\le H^{1-d}.
$$

In particular, if $M$ is any positive integer divisible by every prime at most
$H$, then

$$
\left|\sum_{s\ge1}w(s)-\sum_{s\mid M}w(s)\right|\le H^{1-d}.
$$

The divisor sum includes $1$. No bound on the prime divisors of $M$ above $H$
is needed.

## Depends on

- [Möbius function](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)
- [Euler's totient function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)

## Proof depends on

- [Möbius function](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)
- [Euler's totient function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)
- [Reciprocal real powers on the natural numbers](../../../../Analysis/sequences-and-series/convergence/convergence-tests/the-threshold-for-convergence-of-a-p-series/reciprocal-real-powers-on-the-natural-numbers.md)
- [Squarefree divisors as products of distinct primes](squarefree-divisors-as-products-of-distinct-primes.md)

## Expansion

Compare the absolute weights with $s^{-d}$ and bound the latter for $s>H$ by
$H^{2-d}/(s(s-1))$. Show that every squarefree index at most $H$ divides $M$.

## Sources

Derived by comparison with a convergent series and a telescoping bound on its tail.
