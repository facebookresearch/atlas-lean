# Independence of the continuum hypothesis from ZFC

If first-order ZFC is syntactically consistent, it proves neither CH nor its negation:

$$
\operatorname{Con}(\mathrm{ZFC})\quad\Longrightarrow\quad
(\mathrm{ZFC}\nvdash\mathrm{CH})\ \land\ (\mathrm{ZFC}\nvdash\neg\mathrm{CH}).
$$

Here CH is a sentence in the membership language; consistency means that no finite derivation proves a contradiction. The two proof inputs have opposite signs. Cohen's consistency of ZFC with $\neg\mathrm{CH}$ rules out a ZFC proof of CH. Gödel's consistency of ZFC with CH rules out a ZFC proof of $\neg\mathrm{CH}$.

Neither input assumes that an externally countable transitive model of all of ZFC exists. The [Cohen extension of a specified ground model](../../forcing/generic-extensions/cohen-reals-violate-ch.md) is a different result: its conclusion is about what holds *in that extension*, not that CH is false in the ambient universe.

## Depends on

- [ZFC: Zermelo–Fraenkel set theory with the axiom of choice](../../axiomatic-set-theory/zermelo-fraenkel-axioms/zfc-axioms.md)
- [CH and GCH as sentences of the language of set theory](../../axiomatic-set-theory/zermelo-fraenkel-axioms/ch-and-gch-sentences.md)
- [Consistent set of formulas](../../../Logic/first-order-logic/g-del-s-completeness-theorem/consistent.md)
- [Provability from a set of formulas](../../../Logic/first-order-logic/first-order-natural-deduction/provable.md)

## Proof depends on

- [Gödel's relative consistency of V = L, AC and GCH](../../axiomatic-set-theory/constructible-universe/goedel-relative-consistency.md)
- [Cohen's relative consistency of the negation of CH](../../forcing/generic-extensions/cohen-relative-consistency-of-not-ch.md)

## Sources

- P. Koellner, *The continuum hypothesis*, Stanford Encyclopedia of Philosophy, first published
  22 May 2013, §1, Theorems 1.1 (Gödel 1938) and 1.2 (Cohen 1963).
  <https://plato.stanford.edu/archives/fall2023/entries/continuum-hypothesis/>
- T. Y. Chow, "A beginner's guide to forcing", in T. Y. Chow and D. C. Isaksen (eds.),
  *Communicating Mathematics*, Contemporary Mathematics 479, American Mathematical Society, 2009,
  pp. 25–40, <https://doi.org/10.1090/conm/479/09340>, cited from the accepted version,
  <https://arxiv.org/abs/0712.1320v2>: Section 3.3 and its
  footnote 3 (standard and transitive models; the existence of a standard model of ZFC is a stronger
  assumption than the consistency of ZFC) and Section 7 (forcing over a countable standard transitive
  model).
