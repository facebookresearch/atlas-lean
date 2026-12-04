# A unimodular pair admits a coprime residue adjustment

Let $A$ be a Dedekind domain, $J\ne0$ an ideal, and $aA+bA=A$. There is $t\in A$ such that $(b+ta)A+J=A$.

## Proof sketch

The quotient $B=A/J$ is semilocal. Apply the ordinary unit-ideal unit-shift theorem to the unimodular pair $(\bar b,\bar a)$ over $B$. Lift its coefficient to $t\in A$. An inverse of $\bar b+\bar t\bar a$ lifts to an element whose product with $b+ta$ is $1$ modulo $J$, which proves $(b+ta)A+J=A$. No proper-ideal pair swap is used.

## Depends on

- [Ideal of a ring](../../commutative-rings/ideal.md)

## Proof depends on

- [A nonzero principal quotient of a Dedekind domain is semilocal](../../dedekind-domains/characterizations-of-dedekind-domains/nonzero-principal-quotient-is-semilocal.md)
- [A semilocal unimodular pair can be shifted to a unit](../../local-rings/local-rings-and-residue-fields/semilocal-rings/semilocal-unimodular-pair-unit-shift.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33 (1967), 59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), §2, ordinary semilocal reduction and coprime-residue adjustment immediately after Lemma 2.1, printed p.66.
