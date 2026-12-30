# A nonzero quasinilpotent operator with a transitive commutant, as a statement

This is the statement that on every separable infinite-dimensional complex Hilbert space $H$ there is a nonzero bounded operator $T$ with $\|T^n\|^{1/n}\to0$ as $n\to\infty$. Write $T'=\{A\in B(H):AT=TA\}$. This is a proper unital subalgebra, closed for pointwise norm convergence on $H$ (the strong operator topology), and if a closed complex linear subspace $K$ satisfies $AK\subset K$ for every $A\in T'$, then $K=0$ or $K=H$. The common-invariance conclusion is not about invariance under $T$ alone.

Foiaş, Jung, Ko and Pearcy (2005) obtained hyperinvariant-subspace theorems for some quasinilpotent operators and "reduce the hyperinvariant subspace problem for quasinilpotent operators to a special subcase". An operator as in the statement here, answering the hyperinvariant-subspace problem negatively, has been claimed in an OpenAI preprint, "Backward intertwiners and a transitive commutant" (27 September 2026).

## Depends on

- [The commutant of a bounded operator](commutant-of-a-bounded-operator.md)

## Expansion

The [commutant definition](commutant-of-a-bounded-operator.md) supplies the meaning of $T'$. The [universality and quasiaffinity criterion](hyperinvariant-subspace-outside-universal-quasiaffinities.md) and the [compact-restriction reduction](quasinilpotent-hyperinvariant-compact-restriction-reduction.md) explain the settled background, not the proof of the claimed example. Separate pages for quasinilpotence, strong operator closure and transitivity, and for the preprint's backward-intertwiner construction and its intermediate results, remain to be added from the cited challenge files and preprint.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.BackwardIntertwiners.direct_algebra_corollary` in the challenge file [lean/ComparatorChallenges/BackwardIntertwiners.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BackwardIntertwiners.lean#L36-L39), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BackwardIntertwiners.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.Hyperinvariant.main_theorem` in the challenge file [lean/ComparatorChallenges/HyperinvariantSubspaces.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/HyperinvariantSubspaces.lean#L27-L39), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/HyperinvariantSubspaces.json), which permits only the axioms propext, Quot.sound and Classical.choice, a companion statement with the same operator conclusion.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/293.md)
- C. Foiaş, I. B. Jung, E. Ko and C. Pearcy, *On quasinilpotent operators. III*, J. Operator Theory 54 (2005), 401–414: abstract; read at the journal's site, <https://jot.theta.ro/jot/archive/2005-054-002/2005-054-002-013.pdf>.
- OpenAI, *Backward intertwiners and a transitive commutant* (27 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Backward-intertwiners-and-a-transitive-commutant-September-27-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
