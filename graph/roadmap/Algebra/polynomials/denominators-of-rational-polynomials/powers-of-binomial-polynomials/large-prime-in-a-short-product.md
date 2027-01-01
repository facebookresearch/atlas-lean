# A prime greater than twice the length of a short product

Let $k,N$ be integers with $k\ge 2$ and $N\ge 9k$. Then there is a prime $p>2k$ dividing

$$
(N-k+1)(N-k+2)\cdots N.
$$

Equivalently, some prime $p>2k$ divides $\binom{N}{k}$. The lower bound on $k$ matters:
for $k=1$ the last integer alone can be a power of two.

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)

## Proof depends on

- [Prime divisibility in a numerator block](../../../../NumberTheory/special-numbers/binomial-coefficients/a-consecutive-factor-test-for-binomial-divisibil/detecting-a-prime-factor-in-the-numerator-block.md), with $k < p$.
- [Additivity of the valuation of a product](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md)
- [Binomial theorem](../../../../Combinatorics/binomial-coefficients/binomial-sums/binomial-theorem.md)
- [Upper bound for the prime-counting function](../../../../NumberTheory/integer-sequences/arithmetic-of-sequences/sets-of-remainders/prime-counting-le-thirteen-tenths.md), at $2k$.
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Power series of the exponential function](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)

## Expansion

Separate the lengths $2,3,4$ from the binomial coefficient comparison for $k\ge5$.
For a fixed length, isolate the finite checks before the comparison becomes strict and the
argument that it stays strict for larger $N$.

## Sources

The bound is derived here. The convention for $\binom{N}{k}$ is
$N!/(k!(N-k)!)$.
