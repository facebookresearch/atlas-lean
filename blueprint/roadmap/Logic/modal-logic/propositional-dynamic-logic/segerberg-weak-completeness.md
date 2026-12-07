# Weak completeness of the Segerberg system for PDL

For every PDL formula $\varphi$, if $M,w \models \varphi$ at every world $w$ of every
standard PDL model $M$, then $\vdash_S \varphi$. This is theoremhood, with no set of
hypotheses, and includes formulas with tests inside iterations and modal formulas inside
tests.

If $\varphi$ is not derivable, $\neg\varphi$ is consistent and extends to a maximal
consistent set. In the canonical nonstandard interpretation this set is a world satisfying
$\neg\varphi$. Filtration through $\operatorname{FL}(\neg\varphi)$ preserves its truth
at the corresponding world of a standard model.

## Depends on

- [Segerberg derivability for PDL](segerberg-derivability.md)
- [PDL model](propositional-dynamic-logic-pdl/model.md)
- [Satisfaction of PDL formulas](propositional-dynamic-logic-pdl/sat.md)

## Proof depends on

- [The canonical nonstandard PDL interpretation](pdl-canonical-nonstandard-interpretation.md)
- [PDL filtration lemma](pdl-filtration-lemma.md)
- [Zorn's lemma](../../../Order/ordered-sets/zorns-lemma.md) (the maximal consistent extension).

## Sources

- D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic*, MIT Press, 2000, §7.1, Lemma 7.1(ii), p. 204, and Theorem 7.6, p. 208. The calculus is Axiom System 5.5 of the same book; no translation to a different calculus is used.
