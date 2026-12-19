# Gödel's second incompleteness theorem for the canonical PA predicate

Take first-order Peano arithmetic (PA) with Smith's Hilbert proofs. For a sentence $A$ in the language of arithmetic, write $\mathrm{PA}\vdash A$ for the existence of such a proof and $\Box A$ for the canonical provability predicate applied to the numeral for the code of $A$. Use $\bot$ as an abbreviation for $0=S0$, where $S$ is successor. The consistency sentence for this proof predicate is

$$
\mathrm{Con}_{\mathrm{PA}} := \neg\Box\bot.
$$

If PA is consistent, meaning $\mathrm{PA}\nvdash\bot$, then

$$
\mathrm{PA}\nvdash\mathrm{Con}_{\mathrm{PA}}.
$$

## Depends on

- [Language of arithmetic](../../../Logic/first-order-logic/peano-arithmetic-and-robinson-s-q/arithmetic-language.md)
- [Numerals](../../../Logic/first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md)
- [Peano arithmetic](../../../Logic/first-order-logic/peano-arithmetic-and-robinson-s-q/patheory.md)
- [Provability in Peano arithmetic](../../../Logic/proof-theory/g-del-s-incompleteness-theorems/paprovable.md)
- [Consistency of Peano arithmetic](../../../Logic/proof-theory/g-del-s-incompleteness-theorems/paconsistent.md)
- [The canonical provability predicate for PA](canonical-pa-provability.md)

## Proof depends on

- [Arithmetization of syntax and the diagonal lemma](../../../Logic/proof-theory/arithmetization-of-syntax-and-the-diagonal-lemma.md)
- [The Hilbert–Bernays–Löb conditions for PA](pa-derivability-conditions.md)
- [Gödel's second incompleteness theorem, abstract Hilbert–Bernays–Löb form](../../../Logic/proof-theory/g-del-s-incompleteness-theorems/hilbert-bernays-lob-second-incompletenes.md)

## Sources

- Peter Smith, [*An Introduction to Gödel's Theorems*](https://logicmatters.net/igt/pdfs/GodelBookLM.pdf), second edition, Logic Matters corrected reprint, August 2020, §31.1, pp. 233–234 and §31.3, Theorem 31.1, pp. 235–236. For the fixed point and derivability conditions: §§24.3–24.4, Theorems 24.2–24.4, pp. 179–181; §§33.1–33.2, Theorems 33.2–33.3, pp. 245–248; §§35.1–35.2, pp. 258–260.
