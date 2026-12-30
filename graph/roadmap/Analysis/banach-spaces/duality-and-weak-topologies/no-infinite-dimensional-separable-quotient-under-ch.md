# Failure of the separable quotient assertion under the continuum hypothesis, as a statement

Assume $|\mathbb R|=\aleph_1$. This is the statement that, for each of the scalar fields $\mathbb R$ and $\mathbb C$, the assertion that every infinite-dimensional Banach space has a bounded linear surjection onto an infinite-dimensional separable Banach space is false. In each instance the ambient and quotient space range over the same arbitrary universe. The conclusion does not establish the positive consistency direction or remove the continuum hypothesis.

Ferrando, Kąkol, López-Pellicer and Śliwa (2018) write that "the classic separable quotient problem remains open". Its independence of ZFC, relative to the consistency of ZFC with a measurable cardinal, and in particular the negative statement here under the continuum hypothesis, has been claimed in an OpenAI preprint, "Relative independence of the separable quotient problem" (23 September 2026).

## Depends on

- [CH and the cardinality of the continuum](../../../SetTheory/cardinal-arithmetic/continuum-hypothesis/equivalent-forms-of-the-continuum-hypoth.md)

## Expansion

The page on [separable quotients from failure of weak-star sequential compactness](banach-alaoglu-theorem/separable-quotients-from-failure-of-weak-star-sequential-compactness.md) gives a necessary condition on any counterexample: its dual unit ball must be weak-star sequentially compact. Add pages for the remaining definitions and for the intermediate results in the cited preprint’s counterexample construction, with exact locators in the preprint and the formal development.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.SeparableQuotient.negative_main` in the challenge file [lean/ComparatorChallenges/SeparableQuotientNegative.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SeparableQuotientNegative.lean#L26-L27), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SeparableQuotientNegative.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/323.md)
- J. C. Ferrando, J. Kąkol, M. López-Pellicer and W. Śliwa, *On the separable quotient problem for Banach spaces*, Funct. Approx. Comment. Math. 59 (2018), 153–173, <https://doi.org/10.7169/facm/1704>: abstract; read in [arXiv:1709.09646](https://arxiv.org/abs/1709.09646).
- OpenAI, *Relative independence of the separable quotient problem* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Relative-independence-of-the-separable-quotient-problem-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
