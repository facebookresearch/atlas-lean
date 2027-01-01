# A finite lcm from complementary divisors

Let $R$ be a commutative integral domain in which every pair of nonzero elements
admits a gcd. Let $a_1,\ldots,a_m$ be nonzero, $m\ge1$, and choose any nonzero
common multiple $P$. Write $P=a_i b_i$ for each $i$.

The $b_i$ admit a gcd $g$, meaning a common divisor divisible by every common
divisor. For any such $g$ there is a unique $L$ with $P=gL$. It is nonzero and
satisfies

$$
L\mid y\quad\Longleftrightarrow\quad a_i\mid y\text{ for every }1\le i\le m
\qquad(y\in R).
$$

Thus every nonempty finite family of nonzero elements has a least common multiple:
one may take $P=\prod_{i=1}^m a_i$ in this construction.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../rings-and-fields/domain.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../rings-and-fields/commutative-ring-with-identity.md)
- [Divisibility in a semigroup](../divisibility-in-a-semigroup/statement.md)

## Proof depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../rings-and-fields/domain.md): cancel nonzero factors when reversing divisibility among the divisors of $P$.

## Expansion

Check leastness for a common multiple $y$ that need not divide $P$, reducing first
to a common multiple dividing $P$. Treat $y=0$ separately.

## Sources

Derived from cancellation and the defining property of a gcd. No normalization of
representatives is needed.
