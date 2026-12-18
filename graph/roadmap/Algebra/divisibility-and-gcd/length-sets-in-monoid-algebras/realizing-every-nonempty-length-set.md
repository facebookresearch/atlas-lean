# One monoid algebra realizes every nonempty set of lengths at least two

Let $D$ be a commutative integral domain with identity. The **ascending chain condition on principal ideals** (ACCP) means that every chain $(d_1)\subseteq(d_2)\subseteq\cdots$ of principal ideals is eventually constant.

In a domain $R$, an **atom** is a nonzero nonunit $a$ such that whenever $a=bc$, one of $b,c$ is a unit. For a nonzero nonunit $f$, its **length set** $\mathsf L_R(f)$ consists of those positive integers $\ell$ for which $f=u a_1\cdots a_\ell$, with $u$ a unit of $R$ and each $a_j$ an atom of $R$. Repeated factors count toward the length; two factorizations of equal length contribute just one integer to the set.

For an additive submonoid $M$ of a rational vector space $V$, the monoid algebra $D[M]$ has basis $\{X^m:m\in M\}$ over $D$. Its elements are finite sums with coefficients in $D$, and its multiplication is determined by $X^m X^{m'}=X^{m+m'}$. In the construction $V$ is a direct sum of copies of $\mathbb Q$; **positive** means that the coordinates of each element of $M$ are all nonnegative, with only finitely many nonzero.

**Theorem (Geroldinger–Gotti, Theorem 1.1).** If $D$ satisfies ACCP, there exist a $\mathbb Q$-vector space $V$ and a positive additive submonoid $M\subseteq V$ such that $D[M]$ is a domain satisfying ACCP and

$$
\forall\,\varnothing\ne L\subseteq\{2,3,4,\ldots\},\quad \exists\, f\in D[M]\text{ a nonzero nonunit with }\mathsf L_{D[M]}(f)=L.
$$

The same $D[M]$ works for finite and infinite $L$. The factorizations themselves are finite; it is their set of possible lengths that may be infinite.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../rings-and-fields/domain.md) supplies the domain condition for $D$, here a commutative ring with identity.
- [Ideal of a ring](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md) describes $(d)$ as the ideal of multiples of $d$. ACCP concerns only these ideals, not arbitrary ascending chains of ideals.
- [Irreducible elements in a monoid](../irreducible-elements.md) gives the atom condition in the multiplicative monoid of nonzero elements of $R$; the unit $u$ does not add a factor to the length.
- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md) supplies the units of $R$ used in the atom condition and in the length set.
- [Module over a semiring](../../modules/module.md) covers the $\mathbb Q$-vector space $V$, a module over the field $\mathbb Q$.
- In the chosen direct sum, a vector has finitely supported rational coordinates (`Finsupp`), and positivity in $M$ is tested coordinate by coordinate. In $D[M]$ the coefficient function is instead indexed by $M$ (`AddMonoidAlgebra`); this generalizes the finite sums in [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) from exponents in $\mathbb N$ to exponents in $M$.

## Proof depends on

- Theorem 3.6 constructs, for any one prescribed $L$, an ACCP submonoid of the additive nonnegative rationals in which the exponent $1$ has length set $L$.
- Lemma 2.2(2) and Proposition 4.1 put these monoids into a single finite-support direct sum satisfying ACCP, where a divisor of an element in one summand stays in that summand and hence introduces no extra lengths.
- Section 4(i)–(ii), recalling Gilmer’s domain criterion and Anderson–Juett’s ACCP criterion, applies them to the cancellative, torsion-free monoid $M$ whose only additive unit is zero and to the coefficient domain $D$ with ACCP.
- In the proof of Theorem 1.1, a divisor of a monomial with unit coefficient is again a monomial with unit coefficient, so passing from $m$ to $X^m$ preserves the entire length set inside $D[M]$.

## Expansion

Formalize the length set for nonzero nonunits, assemble the individual realizations in one positive monoid, and transfer their lengths to the monoid algebra without admitting further atom lengths.

## Related results

- [Realizing a multiset of factorization lengths in integer-valued polynomials](https://github.com/facebookresearch/atlas-lean/blob/952df9328fc9434af91bc954c51df880112dadf2/graph/roadmap/RingTheory/factorization-domains/integer-valued-polynomial-factorization-lengths/exact-length-multiset.md) prescribes a finite list of lengths in $\operatorname{Int}(\mathbb Z)$, counting distinct factorization classes even when their lengths agree. Here the prescribed object is a set of lengths, possibly infinite.
- [A strongly atomic polynomial ring over a ring without atoms](https://github.com/facebookresearch/atlas-lean/blob/54aa8898a8679fc6152bc20d8bc7c95744708e23/graph/roadmap/Algebra/divisibility-and-gcd/atomicity-after-polynomial-extension/strong-atom-lengths.md) studies existence of strong factorizations after polynomial extension, rather than which length sets a single domain can realize.

## Sources

- Alfred Geroldinger and Felix Gotti, *On monoid algebras having every nonempty subset of $\mathbb N_{\ge2}$ as a length set*, *Mediterranean Journal of Mathematics* **22** (2025), no. 3, Paper 69. DOI: `10.1007/s00009-025-02835-0`; Zbl 1569.13001. Locators for [arXiv:2404.11494v1](https://arxiv.org/pdf/2404.11494v1): Theorem 1.1, p. 2; monoid and factorization conventions, pp. 3–4; coordinate order, p. 7; Theorem 3.6, pp. 9–11; Proposition 4.1 and the proof of Theorem 1.1, pp. 11–12.
