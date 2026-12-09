# A separable stably finite algebra without tracial states, as a statement

This is the statement that there exists a nonzero separable unital complex $C^*$-algebra in which every isometry in every positive-size matrix algebra is unitary, but on which no positive complex-linear functional is at once normalized by $\tau(1)=1$ and tracial, meaning $\tau(ab)=\tau(ba)$ for all $a,b$. This clause neither assumes simplicity nor claims absence of normalized two-quasitraces.

Haagerup (2014) proved that "all 2-quasitraces on a unital exact C*-algebra are traces", with the consequence that "Every stably finite exact unital C*-algebra has a tracial state", and called this "a partial solution to a well known problem of Kaplansky". The statement here, for an algebra that need not be exact, has been claimed in an OpenAI preprint, "A counterexample to Kaplansky's quasitrace conjecture and failure of tensor-product stable finiteness" (23 September 2026).

## Expansion

Separate the finite tuple certificate (column sum the unit and row sum strictly below the unit) from its tracial obstruction. Transfer the obstruction by pulling tracial states back along the quotient map, and then verify the separable extraction retains the obstruction and all positive-size matrix finiteness conditions.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.KaplanskyConsequences.stable_finiteness_bundle` in the challenge file [lean/ComparatorChallenges/KaplanskyStableFiniteness.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/KaplanskyStableFiniteness.lean#L237-L241), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/KaplanskyStableFiniteness.json), which permits only the axioms propext, Quot.sound and Classical.choice; this page states its third conjunct, `TraceFreeStablyFinite`.
- U. Haagerup, *Quasitraces on exact C\*-algebras are traces*, C. R. Math. Rep. Acad. Sci. Canada 36 (2014), 67–92: abstract; read in [arXiv:1403.7653](https://arxiv.org/abs/1403.7653).
- OpenAI, *A counterexample to Kaplansky's quasitrace conjecture and failure of tensor-product stable finiteness* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-counterexample-to-Kaplanskys-quasitrace-conjecture-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
