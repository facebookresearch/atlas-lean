# Extending a factorization from proper divisors

Let $(a_j)_{j\ge1}$ be a strong divisibility sequence of nonzero elements in a
commutative gcd-domain $R$. Fix $n\ge1$ and let $D$ be the set of positive proper
divisors of $n$. Suppose nonzero elements $b_d\in R$ are given **only** for
$d\in D$ and satisfy

$$
a_j=\prod_{d\mid j} b_d\qquad(j\in D).
$$

Then $\prod_{d\in D} b_d$ divides $a_n$ in $R$. Consequently there is a unique
nonzero $b_n\in R$ for which $a_n=b_n\prod_{d\in D}b_d$. For $n=1$ the empty
product is $1$ and the extension is $b_1=a_1$.

## Depends on

- [Strong divisibility in a gcd-domain](gcd-of-sequence-terms.md)
- [Divisibility in a semigroup](../divisibility-in-a-semigroup/statement.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../rings-and-fields/domain.md)

## Proof depends on

- [The gcd of two positive indices](gcd-of-positive-indices.md): the common index of two incomparable proper divisors is a proper divisor of each.
- [Strong divisibility in a gcd-domain](gcd-of-sequence-terms.md): use the gcd condition before cancelling the shared product.
- [Relative primality in a monoid](../relative-primality-in-a-monoid/statement.md): the two factors at incomparable indices have no common nonunit divisor.
- [Multiplying relatively prime divisors](../relative-primality-in-a-monoid/multiplying-relatively-prime-divisors.md): combine the two divisibilities left after cancelling the common factors.
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../rings-and-fields/domain.md): a product of nonzero factors can be cancelled.

## Expansion

Prove divisibility by the product on each divisor-closed subset of $D$ by induction
on its size. When it has two distinct maximal elements under divisibility, remove
one at a time. Do not assume a factorization at $n$ or any larger index.

## Sources

Derived from strong divisibility by finite induction. For the full sequence
problem see A. Nowicki, *Strong divisibility and lcm-sequences*, arXiv:1310.2416v1,
§1, Theorem 1.2, p. 3, attributed there to Bliss, Fulan, Lovett and Sommars.
