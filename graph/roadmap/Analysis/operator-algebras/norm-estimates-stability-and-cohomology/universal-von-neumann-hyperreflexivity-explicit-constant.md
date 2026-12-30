# Universal hyperreflexivity with an explicit bound, as a statement

This is the statement that, in any complete complex Hilbert space $H$, for every von Neumann algebra $M\subseteq\mathcal B(H)$ and operator $T$, the operator-norm distance from $T$ to $M$ is at most $2C\sup_e\|(1-e)Te\|$, over self-adjoint idempotents $e$ in the commutant of $M$. The explicit constant is given by $R=4\sqrt2$, $L=(1+4R)^2$, $K=6\pi^2(1+4L)$, $F=\max(3K+2,1+2R,2)$ and $C=3F+2$.

Pisier (1997) wrote that a C*-algebra of infinite similarity degree "would solve (negatively) a well known open problem, due to Kadison", the problem whether every bounded homomorphism of a C*-algebra into the bounded operators is similar to a *-homomorphism. The statement here, with this explicit constant, has been claimed in an OpenAI preprint, "Kadison's similarity theorem through uniform derivation estimates" (23 September 2026), together with a positive answer to that problem.

## Proof depends on

- [Universal bound for amplified von Neumann algebra commutators, as a statement](uniform-matrix-commutator-bound.md).

## Expansion

- Add pages, each with its source (the challenge file and the OpenAI preprint cited below), for the definitions this statement uses and for the intermediate results of the preprint's proof.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.KadisonSimilarity.universalHyperreflexivity` in the challenge file [lean/ComparatorChallenges/KadisonSimilarity.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/KadisonSimilarity.lean#L111-L112), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/KadisonSimilarity.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/288.md)
- G. Pisier, *The similarity degree of an operator algebra*, [arXiv:math/9706211](https://arxiv.org/abs/math/9706211) (1997): the remark on Kadison's problem in the introduction; the published version was not read.
- OpenAI, *Kadison's similarity theorem through uniform derivation estimates* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Kadisons-similarity-theorem-through-uniform-derivation-estimates-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
