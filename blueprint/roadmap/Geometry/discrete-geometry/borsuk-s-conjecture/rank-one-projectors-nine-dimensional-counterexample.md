# Rank-one projector set with no ten smaller-diameter pieces, as a statement

Let $P=\{uu^{\mathsf T}:u\in\mathbb R^4,\|u\|_2=1\}$ in the space of real $4\times4$ matrices with Frobenius distance. This is the statement that $P$ is compact, is contained in the affine space of symmetric matrices of trace one, and has diameter $\sqrt2$, and that no ten sets $C_1,\dots,C_{10}$ with each $C_i\subseteq P$ and $P\subseteq\bigcup_iC_i$ have all diameters strictly below $\sqrt2$. The ambient affine space is nine-dimensional; the assertion neither selects a finite witness nor asserts the least failure dimension.

Borsuk (1933) asked whether each bounded set in $n$-dimensional Euclidean space with at least two points can be divided into $n+1$ parts of smaller diameter. As of 9 December 2026, the lowest dimension in which this is known to fail in the refereed literature is $64$ (Jenrich and Brouwer, 2014). A proof of the statement here has been claimed in an OpenAI preprint, "A nine-dimensional counterexample to Borsuk's covering assertion" (23 September 2026), Theorem 1.1.

This library's maintainers checked the cited formal development independently on 9 December 2026: Comparator against the challenge with only the three standard axioms, a kernel replay of every project module in the closure, and a second independent kernel (nanoda).

## Depends on

- [Borsuk cover predicate](has-borsuk-cover.md)

## Expansion

Reuse the existing Borsuk cover predicate only after checking its extended diameter and arbitrary-cover conventions against this fixed compact set. Derive the distance identity from $\|u\|=\|v\|=1$ and isolate the ten-piece obstruction; existing high-dimensional finite witnesses do not establish this one.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.BorsukNine.main_theorem` in the challenge file [lean/ComparatorChallenges/BorsukNine.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BorsukNine.lean#L25-L30), with its local definitions at lines 7–23 and the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BorsukNine.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/156.md)
- T. Jenrich and A. E. Brouwer, *A 64-dimensional counterexample to Borsuk's conjecture*, Electronic Journal of Combinatorics 21(4) (2014), #P4.29, <https://doi.org/10.37236/4069>: abstract and Section 1, which also states Borsuk's question (K. Borsuk, *Drei Sätze über die n-dimensionale euklidische Sphäre*, Fundamenta Mathematicae 20 (1933), as cited there).
- OpenAI, *A nine-dimensional counterexample to Borsuk's covering assertion* (23 September 2026, released in the openai/math repository), Theorem 1.1, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-nine-dimensional-counterexample-to-Borsuks-covering-assertion-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
