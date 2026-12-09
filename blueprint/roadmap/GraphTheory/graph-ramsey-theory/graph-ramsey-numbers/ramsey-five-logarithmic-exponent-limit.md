# Logarithmic exponent limit for R(5,t), as a statement

This is the statement that, for the least order $R(5,t)$ forcing a clique of size five or an independent set of size $t$, as natural $t\to\infty$,

$$
\frac{4\log t-\log R(5,t)}{\log\log t}\longrightarrow 3.
$$

The expression is real and all logarithms are natural. The limit is along every natural order, not a subsequence.

Bohman and Keevash (2010, Theorem 1.2) proved a lower bound of order $t^3$ up to a power of $\log t$, noting that "the best known general upper bound is essentially t^{s−1} (up to a polylogarithmic factor in t)"; the upper bound $R(5,t)=O(t^4/(\log t)^3)$ is the case $k=5$ of the bound of Ajtai, Komlós and Szemerédi (1980). Bradač (2026, preprint) improves the lower bound to $\Omega(t^4/(\log t)^6)$. This limit, together with the two-sided bounds $t^4/(\log t)^{3+\epsilon}\le R(5,t)\le Ct^4/(\log t)^3$, has been claimed in an OpenAI preprint, "The sharp logarithmic exponent of r(5, t)" (September 24, 2026). This library's maintainers checked the cited formal development independently on 9 December 2026: Comparator against the challenge with only the three standard axioms, a kernel replay of every project module in the closure, and a second independent kernel.

## Depends on

- [Classical graph Ramsey number](graph-ramsey.md)

## Proof depends on

- [Sharp logarithmic bounds for R(5,t), as a statement](sharp-logarithmic-exponent-ramsey-five.md)

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.SharpRamseyFive.main` in the challenge file [lean/ComparatorChallenges/RamseyFive.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RamseyFive.lean#L14-L26), whose configuration permits only the axioms propext, Quot.sound and Classical.choice, and the solution module `OAI.Combinatorics.RamseyFive.Main`; this page states its second conjunct, `SharpExponent`.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/170.md)
- T. Bohman and P. Keevash, *The early evolution of the H-free process*, Invent. Math. 181 (2010), 291–336, <https://doi.org/10.1007/s00222-010-0247-x>: Theorem 1.2 and the remark after it; read in [arXiv:0908.0429v1](https://arxiv.org/abs/0908.0429v1).
- M. Ajtai, J. Komlós and E. Szemerédi, *A note on Ramsey numbers*, J. Combin. Theory Ser. A 29 (1980), no. 3, 354–360, <https://doi.org/10.1016/0097-3165(80)90030-8>, for the upper bound.
- D. Bradač, *Off-diagonal Ramsey numbers*, preprint, [arXiv:2605.28793v3](https://arxiv.org/abs/2605.28793v3) (2026): abstract (the lower bound for fixed $s \ge 3$).
- OpenAI, *The sharp logarithmic exponent of r(5, t)*, September 24, 2026, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Sharp-Logarithmic-Exponent-of-r-5-t-September-24-2026/paper.pdf). The source is a preprint; no published version is listed.
