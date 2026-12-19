# The Hilbert–Bernays–Löb conditions for PA

In first-order Peano arithmetic (PA), let $\mathrm{PA}\vdash A$ mean that the sentence $A$ has a Hilbert proof. Write $\Box A$ for the result of applying the canonical PA provability predicate to the numeral for the code of $A$, with the same proof system and coding throughout.

This predicate satisfies the Hilbert–Bernays–Löb derivability conditions: for all arithmetic sentences $A$ and $B$,

- if $\mathrm{PA}\vdash A$, then $\mathrm{PA}\vdash\Box A$;
- $\mathrm{PA}\vdash\Box(A\to B)\to(\Box A\to\Box B)$;
- $\mathrm{PA}\vdash\Box A\to\Box\Box A$.

## Depends on

- [Language of arithmetic](../../../Logic/first-order-logic/peano-arithmetic-and-robinson-s-q/arithmetic-language.md)
- [Numerals](../../../Logic/first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md)
- [Peano arithmetic](../../../Logic/first-order-logic/peano-arithmetic-and-robinson-s-q/patheory.md)
- [Provability in Peano arithmetic](../../../Logic/proof-theory/g-del-s-incompleteness-theorems/paprovable.md)
- [The canonical provability predicate for PA](canonical-pa-provability.md)

## Proof depends on

- [Formalized Σ₁ completeness of PA](pa-formalized-sigma-one-completeness.md)

## Sources

- Peter Smith, [*An Introduction to Gödel's Theorems*](https://logicmatters.net/igt/pdfs/GodelBookLM.pdf), second edition, Logic Matters corrected reprint, August 2020, §§24.1–24.2, pp. 177–178, Theorem 24.1 (C1); §§33.1–33.2, pp. 245–246; §§35.1–35.2, pp. 258–260, Theorems 35.1 and 35.3, with Theorem 35.2 for the third condition.
