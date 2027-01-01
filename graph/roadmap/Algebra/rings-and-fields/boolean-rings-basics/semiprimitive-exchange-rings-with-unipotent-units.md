# Semiprimitive exchange rings with unipotent units are Boolean

Let $S$ be an associative ring with identity. Suppose that:

1. the intersection of the maximal left ideals of $S$ is zero;
2. for every $a\in S$ there is an idempotent $e\in Sa$ with $1-e\in S(1-a)$;
3. every element $b$ with a two-sided inverse satisfies $(b-1)^k=0$ for some
   integer $k\ge1$ depending on $b$.

Then $a^2=a$ for every $a\in S$. No commutativity or finiteness is assumed.

## Depends on

- [Ring with identity](../ring-with-identity.md)
- [Idempotent element for a multiplication](../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/idempotent-element.md)
- [Nil left ideal](../../associative-algebras/k-the-s-conjecture/is-nil-left-ideal.md)
- [The Jacobson radical is the intersection of the maximal left ideals](../../../RepresentationTheory/representations-of-groups/modular-representations-of-finite-groups/jacobson-radical-as-intersection-of-maximal-left-ideals.md)
- [Boolean ring](boolean-ring.md)

## Proof depends on

- [A left inverse test for the radical of a left ideal](../../associative-algebras/simple-and-semisimple-rings/semiprimary-rings-and-jacobson-radicals/left-inverse-test-for-the-radical-of-a-left-ideal.md)
- [Idempotent element for a multiplication](../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/idempotent-element.md)
- [Boolean ring](boolean-ring.md)

## Expansion

Starting from a nonzero $s$ with $s^2=0$, find a nonzero idempotent in $Ss$.
Use two square-zero elements in opposite corners to contradict the unit condition.
Then check that idempotents are central and that left inverses are two-sided.

## Sources

Danchev and Lam, *Rings with unipotent units*, DOI 10.5486/PMD.2016.7405,
Theorem 4.1, pp. 459–460, for comparison with the exchange criterion.
The argument here uses the left inverse test and multiplication in complementary corners.
