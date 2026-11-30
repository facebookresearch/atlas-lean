# Length of a module

Let $R$ be a ring and $M$ an $R$-module. The *length* $\ell_R(M) \in \{0, 1, 2, \ldots, \infty\}$
is the Krull dimension of the lattice of submodules of $M$: the supremum of the lengths $n$ of
strictly increasing chains $M_0 \subsetneq M_1 \subsetneq \cdots \subsetneq M_n$ of
submodules.

The length is finite exactly when $M$ has finite length ([`Module.length_ne_top_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L91 "Module.length_ne_top_iff")), that is,
when $M$ has a composition series ([`isFiniteLength_iff_exists_compositionSeries`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/FiniteLength.lean#L85 "isFiniteLength_iff_exists_compositionSeries")); then
$\ell_R(M)$ is the number of steps of any composition series ([`Module.length_compositionSeries`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L65 "Module.length_compositionSeries")),
and length is additive on short exact sequences ([`Module.length_eq_add_of_exact`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L167 "Module.length_eq_add_of_exact")).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.52 (Length), <https://stacks.math.columbia.edu/tag/00IU>.
