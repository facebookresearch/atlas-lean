# When every subring of a Laurent polynomial ring is atomic

Let $R$ be a commutative integral domain, and let $x$ be an indeterminate. The following are equivalent (Coykendall–Gotti–Hasenauer, arXiv v1, Theorem 5.10):

1. For each unital subring $S\subseteq R[x,x^{-1}]$, every nonzero nonunit of $S$ is a finite product of irreducibles of $S$.
2. For some prime $p$, the ring $R$ is a field algebraic over its prime field $\mathbb F_p$.

Condition 1 is called *hereditary atomicity* (Definition 2.1). Both invertibility and irreducibility are tested in $S$, not in the ambient Laurent ring. Condition 2 does not require the field extension to have finite degree.

## Depends on

- An integral domain here is commutative, has $1\ne0$, and has no nonzero zero divisors. Its Laurent polynomials are finite sums $\sum_{i\in\mathbb Z}a_i x^i$, $a_i\in R$ (`LaurentPolynomial`). In a [Subring containing the identity](../../rings-and-fields/subring-with-identity.md), the identity is the same as in the ambient ring.
- By [Irreducible elements in a monoid](../irreducible-elements.md), an atom of $S$ is a nonzero nonunit $a$ such that $a=bc$ in $S$ implies that $b$ or $c$ has its inverse in $S$. Atomicity asks for existence, not uniqueness, of factorizations.
- [A positive characteristic of an integral domain is prime](../../rings-and-fields/integral-domains-and-fields-of-fractions/characteristic-of-an-integral-domain.md), so the prime subring in positive characteristic is $\mathbb F_p$. Algebraicity means that every element satisfies a nonzero polynomial over that subfield (`IsAlgebraic`). If this holds in a domain, adjoining any one of its elements to $\mathbb F_p$ gives a finite domain and hence a field by [Every finite integral domain is a field](../../../FieldTheory/finite-fields/finite-integral-domain-field.md).

## Proof depends on

- If $R$ is algebraic over $\mathbb F_p$ and is a field, Corollary 4.6 gives hereditary atomicity of the rational function field $R(x)$; the Laurent ring embeds there by interpreting $x^{-1}$ as a fraction in $\operatorname{Frac}(R[x])$ (see [Fraction classes of an integral domain form a field](../../rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)), so every one of its subrings is atomic.
- In characteristic zero the subring $T=\mathbb Z[x^n,2x^{-n}:n\ge1]$ obstructs hereditary atomicity: in any factorization of $2$ in $T$ one factor is a monomial $\pm2x^j$, and this is reducible there as $x(\pm2x^{j-1})$ with both factors nonunits.
- In characteristic $p$, a coefficient $w\in R$ transcendental over $\mathbb F_p$ gives the subring $\mathbb F_p[x,wx^{-n}:n\ge0]$, where clearing powers of $x$ and using [The polynomial ring over a unique factorization domain is a unique factorization domain](../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/polynomial-ring-over-a-ufd-is-a-ufd.md) in $\mathbb F_p[x,w]$ forces any factorization of $w$ to contain a scalar multiple of $x^j w$, itself a product of two nonunits in that subring.

## Expansion

Formalize the two obstruction subrings with their own units and atoms, and use the rational-function-field result for the reverse implication.

## Related results

- [A strongly atomic polynomial ring over a ring without atoms](https://github.com/facebookresearch/atlas-lean/blob/54aa8898a8679fc6152bc20d8bc7c95744708e23/graph/roadmap/Algebra/divisibility-and-gcd/atomicity-after-polynomial-extension/strong-atom-lengths.md) (#49502) concerns strong atomicity in an ordinary polynomial ring over a ring with zero divisors. It does not require atomicity of all subrings.

## Sources

- Jim Coykendall, Felix Gotti and Richard Erwin Hasenauer, [*Hereditary atomicity in integral domains*](https://doi.org/10.1016/j.jpaa.2022.107249), *Journal of Pure and Applied Algebra* **227** (2023), no. 4, article 107249. Locators for [arXiv:2112.00264v1](https://arxiv.org/abs/2112.00264v1): atomicity and Definition 2.1 p. 2; Corollary 4.6 p. 8; Theorem 5.10 and the two obstruction subrings pp. 11–12.
