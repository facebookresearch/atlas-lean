# Universal bound for amplified von Neumann algebra commutators, as a statement

This is the statement that there is a single real $C\geq0$ such that for every complex Hilbert space $H$, von Neumann algebra $P\subseteq\mathcal B(H)$, operator $Y\in\mathcal B(H)$, and finite $n\geq0$, the following holds. For $X=(X_{ij})\in M_n(P)$ acting on the Hilbert direct sum $H^n$ by matrix multiplication, and $Y^{(n)}$ acting diagonally there, one has

$$
\|Y^{(n)}X-XY^{(n)}\|\leq C\,\|[Y,\cdot]\!:\!P\to\mathcal B(H)\|\,\|X\|.
$$

The middle norm is the supremum of $\|Ya-aY\|$ over $a\in P$ of operator norm at most one. At $n=0$ the inequality is zero on both sides, so the positive-size version is equivalent. Neither separability nor a type restriction is imposed on $P$.

Pisier (1997) wrote that a C*-algebra of infinite similarity degree "would solve (negatively) a well known open problem, due to Kadison", the problem whether every bounded homomorphism of a C*-algebra into the bounded operators is similar to a *-homomorphism. The statement here has been claimed in an OpenAI preprint, "Kadison's similarity theorem through uniform derivation estimates" (23 September 2026), as one of the uniform derivation estimates through which it claims a positive answer to that problem.

## Expansion

- Add pages, each with its source (the challenge file and the OpenAI preprint cited below), for the definitions this statement uses and for the intermediate results of the preprint's proof.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.KadisonSimilarity.universalCommutatorTheorem` in the challenge file [lean/ComparatorChallenges/KadisonSimilarity.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/KadisonSimilarity.lean#L107-L108), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/KadisonSimilarity.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.Kadison.uniform_commutator` in the challenge file [lean/ComparatorChallenges/UniformCommutator.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/UniformCommutator.lean#L26-L34), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/UniformCommutator.json), which permits only the axioms propext, Quot.sound and Classical.choice, a positive-size form of the same statement.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/288.md)
- G. Pisier, *The similarity degree of an operator algebra*, [arXiv:math/9706211](https://arxiv.org/abs/math/9706211) (1997): the remark on Kadison's problem in the introduction; the published version was not read.
- OpenAI, *Kadison's similarity theorem through uniform derivation estimates* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Kadisons-similarity-theorem-through-uniform-derivation-estimates-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
