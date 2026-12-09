# Sharp logarithmic bounds for R(5,t), as a statement

Let $R(5,t)$ be the least order forcing a clique of size five or an independent set of size $t$ in every simple graph. This is the statement that there is $C>0$ such that for all real $\epsilon>0$ and all large enough natural $t$ (threshold may depend on $\epsilon$),

$$
\frac{t^4}{(\log t)^{3+\epsilon}}\le R(5,t)\le C\frac{t^4}{(\log t)^3}.
$$

The upper constant is independent of $\epsilon$ and the logarithms are natural.

Bohman and Keevash (2010, Theorem 1.2) proved a lower bound of order $t^3$ up to a power of $\log t$, noting that "the best known general upper bound is essentially t^{s−1} (up to a polylogarithmic factor in t)"; the upper bound $R(5,t)=O(t^4/(\log t)^3)$ is the case $k=5$ of the bound of Ajtai, Komlós and Szemerédi (1980). Bradač (2026, preprint) improves the lower bound to $\Omega(t^4/(\log t)^6)$. The bounds above, together with the limit $(4\log t-\log R(5,t))/\log\log t\to3$, have been claimed in an OpenAI preprint, "The sharp logarithmic exponent of r(5, t)" (September 24, 2026). This library's maintainers checked the cited formal development independently on 9 December 2026: Comparator against the challenge with only the three standard axioms, a kernel replay of every project module in the closure, and a second independent kernel.

## Depends on

- [Classical graph Ramsey number](graph-ramsey.md)

## Related results

The lower bound implies the corresponding $s=5$ case of [Erdős Problem 986](https://www.erdosproblems.com/986), formalized as the lower-bound proposition [`offDiagonalRamseyLowerBound`](https://github.com/facebookresearch/atlas-lean/blob/099efaa6aabe39c8022e0f67e7f37ca1c8b8e7c0/WantedExt/GraphTheory/OffDiagonalRamseyLowerBoundErdosProblem986Wanted.lean#L35-L41). Choose any fixed positive epsilon in the log exponent. This implication does not assert the cases $s=3,4$ or the reverse implication.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.SharpRamseyFive.main` in the challenge file [lean/ComparatorChallenges/RamseyFive.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RamseyFive.lean#L14-L26), whose configuration permits only the axioms propext, Quot.sound and Classical.choice, and the solution module `OAI.Combinatorics.RamseyFive.Main`; this page states its first conjunct, `SharpBounds`.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/170.md)
- T. Bohman and P. Keevash, *The early evolution of the H-free process*, Invent. Math. 181 (2010), 291–336, <https://doi.org/10.1007/s00222-010-0247-x>: Theorem 1.2 and the remark after it; read in [arXiv:0908.0429v1](https://arxiv.org/abs/0908.0429v1).
- M. Ajtai, J. Komlós and E. Szemerédi, *A note on Ramsey numbers*, J. Combin. Theory Ser. A 29 (1980), no. 3, 354–360, <https://doi.org/10.1016/0097-3165(80)90030-8>, for the upper bound.
- D. Bradač, *Off-diagonal Ramsey numbers*, preprint, [arXiv:2605.28793v3](https://arxiv.org/abs/2605.28793v3) (2026): abstract (the lower bound for fixed $s \ge 3$).
- OpenAI, *The sharp logarithmic exponent of r(5, t)*, September 24, 2026, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Sharp-Logarithmic-Exponent-of-r-5-t-September-24-2026/paper.pdf). The source is a preprint; no published version is listed.
