# Involutions of rings and semirings

Let $R$ be a unital semiring. An involution is a semiring isomorphism $R\to R^{\mathrm{op}}$ such that, on the common underlying set, applying it twice returns the original element. Writing $x^*$ for the image, this gives $(x+y)^*=x^*+y^*$ and $(xy)^*=y^*x^*$, and it preserves zero and one. The identity on the underlying set is such an involution when multiplication is commutative.

## Idea

Passing to the opposite semiring encodes the reversal of multiplication in the codomain. The twofold-application condition makes the same underlying function serve as its own inverse. Reversal is essential in a noncommutative example such as matrix transpose.

Related reading: [Self-adjoint, skew-adjoint and normal elements](../self-adjoint-skew-adjoint-and-normal-elements/README.md), [Unitary elements and unitary conjugation](../unitary-elements-and-unitary-conjugation/README.md).

## Statements

- [An involution as an isomorphism to the opposite semiring](involution.md)
- [Constructing an involution from a self-inverse antihomomorphism](from-a-self-inverse-map.md) — constructs the isomorphism from the product-reversing operation.
- [An involution detects zero](zero-test.md) — uses invertibility to detect zero.
- [The identity involution on a commutative ring](identity-involution.md) — gives the identity as a special case when the ring is commutative.

## Sources

- John Voight, [*Quaternion Algebras*](https://jvoight.github.io/quat-book.pdf), version 1.0.7u (5 August 2026), Definition 3.2.1 and §3.2.2, p. 36, for the field-linear case, and Example 3.2.7, p. 37, for the identity on the base field.
