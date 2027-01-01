# Successive quotients of prefix least common multiples

Let $a_1,a_2,\ldots$ be nonzero elements of a commutative gcd-domain $R$. Take $L_1=a_1$ and, for each $n\ge2$, choose a least common multiple $L_n$ of $a_1,\ldots,a_n$. Each $L_n$ is nonzero. Since $L_n$ is also a common multiple of the preceding terms, $L_{n-1}\mid L_n$.

The **lcm-sequence** has first term $c_1=a_1$. For $n\ge2$ its term $c_n$ is the quotient in $R$ determined by $L_{n-1}c_n=L_n$. For fixed representatives this equation specifies $c_n$ uniquely; varying the representatives changes it only by a unit. No strong divisibility assumption is made here.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../rings-and-fields/domain.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../rings-and-fields/commutative-ring-with-identity.md)
- [Divisibility in a semigroup](../divisibility-in-a-semigroup/statement.md)
- [Association by a unit](../association-by-a-unit/statement.md)

## Proof depends on

- [A finite lcm from complementary divisors](finite-lcm-from-complementary-divisors.md), for existence and nonvanishing of each prefix lcm.
- [The least multiplier when appending a term](least-multiplier-when-appending-a-term.md), for the unique quotient and its change under new representatives.

## Expansion

Check the initial convention $L_1=c_1=a_1$ against Nowicki, §1, p. 3. For $n\ge2$
specialize the multiplier test to $a_n\mid L_{n-1}t$ and verify that changing the
representative of $L_{n-1}$ contributes the inverse unit to $c_n$.

## Related results

- [The universal property of a finite least common multiple](../the-universal-property-of-a-finite-least-common/statement.md), for a normalized choice of gcd and lcm.

## Sources

- Andrzej Nowicki, [*Strong divisibility and lcm-sequences*](https://arxiv.org/pdf/1310.2416v1), arXiv:1310.2416v1 (9 October 2013), §1, p. 3, after Theorem 1.3. Published in *American Mathematical Monthly* 122 (2015), 958–966, [doi:10.4169/amer.math.monthly.122.10.958](https://doi.org/10.4169/amer.math.monthly.122.10.958).
