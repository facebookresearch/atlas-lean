# A strongly atomic polynomial ring over a ring without atoms

Let $F$ be a perfect field of characteristic $p>0$. Let $S$ be the additive monoid of sequences $\alpha=(\alpha_i)_{i\ge1}$ of nonnegative rational numbers with only finitely many nonzero entries. In the monoid algebra $T=F[S]$, write $x^\alpha=\prod_i x_i^{\alpha_i}$ and $|\alpha|=\sum_i\alpha_i$. Multiplying two such monomials adds their exponent sequences. Define

$$
I=(x^\alpha:|\alpha|>1),\qquad R=T/I.
$$

Thus terms of total exponent **at most one** survive. Let $M$ be the ideal of $R$ consisting of elements whose scalar coefficient (the coefficient of $x^0$) is zero. Write $M[t]$ for the polynomials in the ordinary indeterminate $t$ all of whose coefficients are in $M$.

For a nonzero nonunit $a$ of a commutative ring with identity, Definition 1.1 calls $a$ an **atom** if each equality $a=bc$ gives $(a)=(b)$ or $(a)=(c)$ as principal ideals. It calls $a$ a **strong atom** if $a=bc$ forces at least one of $b$ and $c$ to be a unit. Atomicity, respectively strong atomicity, means that each nonzero nonunit is a finite product of atoms, respectively strong atoms.

Proposition 2.2 shows that $R$ has no atoms among its nonzero nonunits. **Theorem 2.6 (Coykendall–Trentham).** Nevertheless $R[t]$ is strongly atomic. For a nonzero nonunit $f\in R[t]$, the theorem gives the following lengths:

1. If $f$ has a unit coefficient, set $n=\max\{i:\text{the coefficient of }t^i\text{ in }f\text{ is a unit of }R\}$. There is a factorization of $f$ into at most $n$ strong atoms.
2. If $f\in M[t]$ and $f=gh$ for some $g,h\in M[t]$, there is a factorization of $f$ into two strong atoms.
3. If $f\in M[t]$ and no such $g,h\in M[t]$ exist, there is a factorization of $f$ into at most $\deg_t(f)+2$ strong atoms.

These are existence statements about a factorization of each $f$, not bounds on every factorization length.

## Depends on

- [Perfect field](../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/perfect-field.md) describes the field hypothesis; [Quotient ring of a commutative ring by an ideal](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md) gives the construction of $R$ from $T$ and $I$.
- [Ideal of a ring](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md) gives the principal ideal $(a)$ used in the atom condition, whereas [Irreducible elements in a monoid](../irreducible-elements.md) gives the unit-factor condition for a strong atom.
- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md) gives the units of $R$ and $R[t]$, used for nonzero nonunits, for the strong-atom condition and for the unit coefficients of case 1.
- [Characteristic of a field](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) gives the hypothesis that $F$ has characteristic $p>0$.
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) supplies $R[t]$; its degree in $t$ is separate from the total exponent used to truncate coefficients.

## Proof depends on

- Lemma 2.1 identifies the nonunits of $R$ as nilpotents and gives the local ring structure used to pass to $R/M$.
- Proposition 2.2 uses that [Frobenius on a perfect field is bijective](../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/perfect-implies-bijective-frobenius.md) and the divisibility of the exponents by $p$ to take nonassociate $p$th roots of nonzero nonunits.
- Lemma 2.3 tracks a surviving monomial of least total exponent in a nonzero product, controlling the possible $t$-degrees of unit coefficients in its factors.
- Proposition 2.4 supplies a linear strong atom on two fresh variables, used in Theorem 2.6 to replace a splitting in $M[t]$ by a product of two strong atoms.
- Proposition 2.5 bounds the length in the unit-coefficient case by reducing modulo $M$ and taking the degree in $F[t]$.

## Expansion

Construct the quotient with finitely supported rational exponents, distinguish the two atom predicates, and formalize the three short-factorization alternatives in the polynomial extension.

## Related results

- [Kaplansky’s prime-ideal criterion for unique factorization](https://github.com/facebookresearch/atlas-lean/blob/ce6bccd806aa349a727ee247c9e3a3d1ddb29e74/graph/roadmap/RingTheory/factorization-domains/criteria-for-unique-factorization/kaplansky-criterion.md) concerns unique factorization with cancellation; the ring here has zero divisors, and no uniqueness is claimed.

## Sources

- Jim Coykendall and Stacy Trentham, *Spontaneous atomicity for polynomial rings with zero-divisors*, *Journal of Pure and Applied Algebra* **221** (2017), no. 9, 2192–2197. DOI: `10.1016/j.jpaa.2016.12.002`; Zbl 1370.13017. Locators for [arXiv:1612.05976v1](https://arxiv.org/pdf/1612.05976v1): Definition 1.1 on p. 1, construction and Lemma 2.1 on p. 2, Proposition 2.2 on pp. 2–3, Lemma 2.3 and Propositions 2.4–2.5 on pp. 3–4, Theorem 2.6 and proof on pp. 5–6.
