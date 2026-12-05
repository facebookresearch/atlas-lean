# Prime-to-residue-characteristic unit radicals occur in unramified extensions

Let $K$ be a non-archimedean local field of characteristic zero with residue characteristic $p$, and let $m\ge1$ with $p\nmid m$. Every integral unit $u\in K^\times$ has an $m$-th root in a finite unramified extension of $K$.

## Proof sketch

Take a finite separable residue extension in which $X^m-\bar u$ has a root. The complete étale DVR lifting theorem constructs a complete finite étale DVR $W$ with this residue extension. Lift the residue root to $a_0\in W$; the derivative $m a_0^{m-1}$ is a unit. Hensel's lemma gives an actual root in $W$. The normal étale-domain realization embeds its fraction field as an unramified intermediate extension, carrying this root with it. The residue extension is chosen in the same universe as the base DVR.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- [Étale lifts of separable residue extensions](../../../../ramification/exists-etale-dvr-residue-field-equiv-car.md)
- [Hensel's lemma for complete discrete valuation rings](../../../../valuation-rings/henselian-rings-and-hensel-s-lemma/exists-is-root-sub-mem-maximal-ideal-of.md)
- [A finite étale normal domain realizes an unramified field extension](normal-etale-domain-unramified-field-realization.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33 (1967),59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), The unramified unit-radical proof of(A.16), printed p.86, expanded through complete existing native construction/lifting/realization inputs.
