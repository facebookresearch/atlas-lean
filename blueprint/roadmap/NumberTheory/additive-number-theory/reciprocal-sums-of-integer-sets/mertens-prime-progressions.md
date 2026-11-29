# Mertens' theorem for primes in a progression

Let $q\ge 1$ and $1\le a\le q$ be integers with $\gcd(a,q)=1$.
There is a real constant $M(q,a)$ such that, as the real variable $x$ tends
to infinity,

$$
\sum_{\substack{p\le x\\p\text{ prime}\\p\equiv a\pmod q}}\frac1p
=\frac{\log\log x}{\varphi(q)}+M(q,a)
 +O_q\!\left(\frac1{\log x}\right).
$$

Here $\log$ is the natural logarithm and $\varphi$ is Euler's totient.
The modulus is fixed; this is not an error bound uniform in growing $q$.
In particular, the reciprocal series over the primes in each reduced
residue class diverges. No generalized Riemann hypothesis is assumed.

## Depends on

- [Harmonic sum of a set up to a bound](../reciprocal-lcm-sums-of-integer-sets/recip-sum-up-to.md)

## Proof depends on

- [Prime counting in a residue class](../../distribution-of-primes/primes-in-progressions/prime-number-theorem-for-arithmetic-progressions/prime-counting-mod.md)
- [Siegel–Walfisz theorem](../../distribution-of-primes/primes-in-progressions/siegel-walfisz-theorem/siegel-walfisz.md), for a prime-counting error whose partial-summation remainder is integrable.

## Expansion

Separate partial summation for a residue-class prime-counting function,
convergence of the error integral furnished by Siegel–Walfisz, and the
$O_q(1/\log x)$ remainder. Keep the constant's existence separate from any
explicit estimates or uniformity in $q$, and link these intermediate results
before exposing the final asymptotic as a proof task.

## Sources

- Daniel Keliher and Ethan Simpson Lee, *On the constants in Mertens' theorems
  for primes in arithmetic progressions*, arXiv:2306.09981v2, Section 1,
  equation (6): <https://arxiv.org/html/2306.09981v2>. The GRH assumption in
  their later explicit estimates is not part of equation (6).
