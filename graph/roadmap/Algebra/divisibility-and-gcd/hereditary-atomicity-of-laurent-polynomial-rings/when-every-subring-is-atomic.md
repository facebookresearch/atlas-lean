# When every subring of a Laurent polynomial ring is atomic

Let $R$ be a commutative integral domain, and let $x$ be an indeterminate. The following are equivalent (Coykendall–Gotti–Hasenauer, arXiv v1, Theorem 5.10):

1. For each unital subring $S\subseteq R[x,x^{-1}]$, every nonzero nonunit of $S$ is a finite product of irreducibles of $S$.
2. For some prime $p$, the ring $R$ is a field algebraic over its prime field $\mathbb F_p$.

Condition 1 is called *hereditary atomicity* (Definition 2.1). Both invertibility and irreducibility are tested in $S$, not in the ambient Laurent ring. Condition 2 does not require the field extension to have finite degree.

## Depends on

- An integral domain here is commutative, has $1\ne0$, and has no nonzero zero divisors. Its Laurent polynomials are finite sums $\sum_{i\in\mathbb Z}a_i x^i$, $a_i\in R$ (`LaurentPolynomial`). In a [Subring containing the identity](../../rings-and-fields/subring-with-identity.md), the identity is the same as in the ambient ring.
- By [Irreducible elements in a monoid](../irreducible-elements.md), an atom of $S$ is a nonzero nonunit $a$ such that $a=bc$ in $S$ implies that $b$ or $c$ has its inverse in $S$. Atomicity asks for existence, not uniqueness, of factorizations.
- [A positive characteristic of an integral domain is prime](../../rings-and-fields/integral-domains-and-fields-of-fractions/characteristic-of-an-integral-domain.md), so the prime subring in positive characteristic is $\mathbb F_p$.
- [Algebraic extension of fields](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/algebraic-extension.md): $R$ is algebraic over $\mathbb F_p$ when every element of $R$ satisfies a nonzero polynomial with coefficients in $\mathbb F_p$ (`Algebra.IsAlgebraic`).

## Proof depends on

- [Every finite integral domain is a field](../../../FieldTheory/finite-fields/finite-integral-domain-field.md), for the field conclusion in the implication from 1 to 2.
- [Fraction classes of an integral domain form a field](../../rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md): for the implication from 2 to 1, with Corollary 4.6, p. 8.
- [The polynomial ring over a unique factorization domain is a unique factorization domain](../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/polynomial-ring-over-a-ufd-is-a-ufd.md): for the implication from 1 to 2, with the proof of Theorem 5.10, pp. 11–12, and its subrings $\mathbb Z[x^n,2x^{-n}:n\ge1]$ in characteristic $0$ and $\mathbb F_p[x,wx^{-n}:n\ge0]$ in characteristic $p$, for an element $w\in R$ transcendental over $\mathbb F_p$.

## Expansion

Formalize the two obstruction subrings with their own units and atoms, and use the rational-function-field result for the reverse implication.

## Related results

- [A strongly atomic polynomial ring over a ring without atoms](https://github.com/facebookresearch/atlas-lean/blob/54aa8898a8679fc6152bc20d8bc7c95744708e23/graph/roadmap/Algebra/divisibility-and-gcd/atomicity-after-polynomial-extension/strong-atom-lengths.md) (#49502) concerns strong atomicity in an ordinary polynomial ring over a ring with zero divisors. It does not require atomicity of all subrings.

## Sources

- Jim Coykendall, Felix Gotti and Richard Erwin Hasenauer, [*Hereditary atomicity in integral domains*](https://doi.org/10.1016/j.jpaa.2022.107249), *Journal of Pure and Applied Algebra* **227** (2023), no. 4, article 107249. Locators for [arXiv:2112.00264v1](https://arxiv.org/abs/2112.00264v1): atomicity and Definition 2.1 p. 2; Corollary 4.6 p. 8; Theorem 5.10 and the two obstruction subrings pp. 11–12.
