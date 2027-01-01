# Equal and mixed characteristic

Let $R$ be a commutative ring with identity. The characteristic of a ring is the nonnegative generator of the kernel of its canonical map from $\mathbb Z$. For a natural number $n$, the mixed-characteristic predicate $M_R(n)$ means that both of the following conditions hold:

- The map $\mathbb Z\to R$ is injective.
- There is an ideal $I\ne R$ for which the characteristic of $R/I$ is $n$.

The parameter in this predicate is any natural number, not necessarily prime or positive. In particular, at $n=0$ the second condition asks for a characteristic-zero quotient; it does not express a change to positive characteristic. The witness is a proper ideal, not necessarily a maximal one.

## Idea

Characteristic zero in a ring need not pass to every nonzero quotient. Looking at the residue characteristics distinguishes mixed characteristic from admitting rational scalars.

Related reading: [The additive order of one determines the characteristic](../integral-domains-and-fields-of-fractions/characteristic-from-the-identity.md), [A positive characteristic of an integral domain is prime](../integral-domains-and-fields-of-fractions/characteristic-of-an-integral-domain.md), [Quotient ring of a commutative ring by an ideal](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md), [Characteristic of the residue field of a local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/char-p-residue-field-of-nat-cast-mem-max.md), [Residue field of a local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/residue-field-local-ring.md).

## Statements

- [Mixed characteristic witnessed by a proper quotient](mixed-characteristic-via-quotients.md)
- [A unital subsemiring has the same characteristic](characteristic-of-a-unital-subsemiring.md)
- [The characteristic of a local ring is zero or a prime power](characteristic-of-a-commutative-local-ring.md)
- [Testing positive quotient characteristics only at primes](testing-only-prime-characteristics.md)
- [A prime quotient characteristic can be detected at a maximal ideal](prime-characteristic-at-a-maximal-ideal.md)
- [Rational scalars are detected by the characteristics of proper quotients](proper-quotients-and-rational-scalars.md)
- [Positive quotient characteristic obstructs rational scalars](obstruction-to-rational-scalars.md)
- [Proof by characteristic cases for a commutative ring](cases-for-commutative-rings.md)
- [Proof by characteristic cases for an integral domain](cases-for-domains.md)
- [Proof by characteristic cases for a local ring](cases-for-local-rings.md)
- [Characteristic after reduction by a nonunit prime](characteristic-after-reduction-by-a-nonunit-prime.md)

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [§10.160](https://stacks.math.columbia.edu/tag/0323), the discussion following Definition 10.160.4, for the local comparison with residue characteristic.
- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Proposition 10.9.3](https://stacks.math.columbia.edu/tag/00CP), the universal property for extending a homomorphism when the specified denominators map to units; here the denominators are the nonzero integers.
