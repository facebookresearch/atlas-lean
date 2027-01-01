# A separable stably finite algebra without tracial states, as a statement

This is the statement that there exists a nonzero separable unital complex $C^*$-algebra in which every isometry in every positive-size matrix algebra is unitary, but on which no positive complex-linear functional is at once normalized by $\tau(1)=1$ and tracial, meaning $\tau(ab)=\tau(ba)$ for all $a,b$. This clause neither assumes simplicity nor claims absence of normalized two-quasitraces.

Haagerup (2014) proved that "all 2-quasitraces on a unital exact C*-algebra are traces", with the consequence that "Every stably finite exact unital C*-algebra has a tracial state", and called this "a partial solution to a well known problem of Kaplansky". The statement here, for an algebra that need not be exact, has been claimed in an OpenAI preprint, "A counterexample to Kaplansky's quasitrace conjecture and failure of tensor-product stable finiteness" (23 September 2026).

## Expansion

- Add pages, each with its source (the OpenAI preprint cited below), for: a nonzero separable unital $C^*$-algebra in which every isometry in every positive-size matrix algebra is unitary; the absence of a normalized tracial positive linear functional on that algebra.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.KaplanskyConsequences.stable_finiteness_bundle` in the challenge file [lean/ComparatorChallenges/KaplanskyStableFiniteness.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/KaplanskyStableFiniteness.lean#L237-L241), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/KaplanskyStableFiniteness.json), which permits only the axioms propext, Quot.sound and Classical.choice; this page states its third conjunct, `TraceFreeStablyFinite`.
- U. Haagerup, *Quasitraces on exact C\*-algebras are traces*, C. R. Math. Rep. Acad. Sci. Canada 36 (2014), 67–92 (published version not read): abstract; read in [arXiv:1403.7653](https://arxiv.org/abs/1403.7653).
- OpenAI, *A counterexample to Kaplansky's quasitrace conjecture and failure of tensor-product stable finiteness* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-counterexample-to-Kaplanskys-quasitrace-conjecture-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
