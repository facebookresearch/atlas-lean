# A principal ideal splits into retained and inverted prime factors

Let $R$ be a Dedekind domain, $B$ a commutative domain localization at a submonoid $S\subseteq R\setminus\{0\}$, and $0\ne b\in R$. Put $C=(bB)\cap R$. Then $bR=CD$ for a nonzero ideal $D$, with $C+D=R$, $CB=bB$ and $DB=B$. Every prime factor of $C$ is disjoint from $S$, and every prime factor of $D$ meets $S$.

## Proof sketch

The localization map is injective, by cancellation of its nonzero denominators. Thus $C$ and $CB=bB$ are nonzero. The ideal $C$ contains $bR$ and is saturated under multiplication by $S$. If a prime factor $P$ of $C$ met $S$, write $C=PH$ with $H\ne0$. Unique factorization and $P\ne R$ give $PH\subsetneq H$; choosing $x\in H\setminus C$ and $s\in P\cap S$ would give $sx\in C$, contradicting saturation. Reverse divisibility gives $bR=CD$ with $D\ne0$. Extension-contraction gives $CB=bB$, and extension preserves products. In the Dedekind domain $B$, cancel the nonzero ideal $CB$ from $CB=(CB)(DB)$ to obtain $DB=B$. The prime correspondence forces every factor of $D$ to meet $S$. Thus $C,D$ have no common prime factor and are comaximal.

## Depends on

- [Ideal of a ring](../../../commutative-rings/ideal.md)
- [Localization property of a commutative algebra](localization-property.md)

## Proof depends on

- [Unique factorisation of ideals in a Dedekind domain](../../../dedekind-domains/ideal-unique-factorization.md)
- [Ideal divisibility is reverse containment in a Dedekind domain](../../../dedekind-domains/characterizations-of-dedekind-domains/prime-divisors-and-residue-quotients/ideal-divisibility-is-reverse-containment.md)
- [Prime containment is membership in the normalized ideal factors](../../../dedekind-domains/characterizations-of-dedekind-domains/prime-divisors-and-residue-quotients/normalized-ideal-prime-factor-membership.md)
- [A domain localization of a Dedekind domain is Dedekind](../../../dedekind-domains/prime-factorization-of-fractional-ideals/s-integer-localizations/localization-of-a-dedekind-domain.md)
- [Every localized ideal is extended from its contraction](localized-ideal-extension-contraction.md)
- [Extension of ideals preserves products](extension-of-ideal-products.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../localization-prime-correspondence.md)
- [A proper ideal lies in a maximal ideal](../../../commutative-rings/maximal-ideals-and-quotients/proper-ideal-is-contained-in-a-maximal-ideal.md)
- [A maximal ideal is prime](../../../commutative-rings/maximal-ideals-and-quotients/maximal-ideal-is-prime.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33 (1967), 59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), The factorization bA=b1b2, contraction and coprimality step in Lemma2.1, printed pp.65–66; the saturation/cancellation proof exposes its actual inputs.
