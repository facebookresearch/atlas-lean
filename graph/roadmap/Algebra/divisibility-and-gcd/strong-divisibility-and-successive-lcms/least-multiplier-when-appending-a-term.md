# The least multiplier when appending a term

In a commutative integral domain let $L$ be a nonzero least common multiple of
a nonempty finite family of nonzero elements. Append a nonzero element $a$ and
let $K$ be any nonzero least common multiple of the enlarged family.

There is a unique $c$ with $Lc=K$, and $c\ne0$. For every $t$ in the domain,

$$
c\mid t\quad\Longleftrightarrow\quad a\mid Lt.
$$

In particular $c\mid a$. For any other choices $L',K'$ there are units $u,v$
with $L'=uL$, $K'=vK$, and the corresponding quotient is $c'=u^{-1}vc$.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../rings-and-fields/domain.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../rings-and-fields/commutative-ring-with-identity.md)
- [Divisibility in a semigroup](../divisibility-in-a-semigroup/statement.md)
- [Association by a unit](../association-by-a-unit/statement.md)

## Proof depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../rings-and-fields/domain.md): cancellation turns divisibility of the two multiples of $L$ into divisibility of their multipliers.

## Expansion

Use leastness before and after adjoining $a$. Check both directions of the multiplier
test, including $t=0$, and track the two units independently.

## Sources

Derived from the defining property of a least common multiple. For the sequence
notation see Andrzej Nowicki, *Strong divisibility and lcm-sequences*, §1, p. 3,
arXiv:1310.2416v1.
