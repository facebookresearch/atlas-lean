# Nonlinear absorption of c₀ without a linear copy, as a statement

Let $c_0$ be the real Banach space of sequences on $\mathbb N$ tending to zero with the supremum norm. This is the statement that there is a separable real Banach space $Z$ with no bounded linear map $S:c_0\to Z$ having a lower norm bound $c\|x\|\le\|Sx\|$ for all $x$ and some $c>0$. There is a surjective bi-Lipschitz map $Z\times c_0\to Z$ for the maximum product metric, there is a bi-Lipschitz map $c_0\to Z$, and every separable metric space in the same universe admits a bi-Lipschitz map into $Z$. Here bi-Lipschitz means lower and upper distance bounds with constants $0<c\le C$. There is no bounded linear isomorphism $Z\times c_0\cong Z$ with bounded inverse.

Kalton (2008) lists as unsolved "Problem 2. If c0 Lipschitz embeds into a Banach space X, does c0 linearly embed into X?" and, as "one of the central problems of this area", "Problem 3. Let X and Y be separable Banach spaces which are Lipschitz isomorphic; are X and Y linearly isomorphic?" A space answering both negatively has been claimed in an OpenAI preprint, "Bi-Lipschitz Absorption of $c_0$ Without a Linear Copy of $c_0$" (26 September 2026).

## Depends on

- [Bi-Lipschitz embeddings of metric spaces](bilipschitz-embeddings-of-metric-spaces.md)

## Expansion

The definition of a bi-Lipschitz embedding covers the two-sided distance bounds used in the statement. Add source-backed pages for the remaining definitions and for the preprint’s construction of $Z$, the surjective bi-Lipschitz map from $Z\times c_0$ to $Z$, and the argument excluding a linear copy of $c_0$ in $Z$.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.C0Absorption.main_result` in the challenge file [lean/ComparatorChallenges/C0Absorption.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/C0Absorption.lean#L22-L29), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/C0Absorption.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- N. J. Kalton, *The nonlinear geometry of Banach spaces*, Rev. Mat. Complut. 21 (2008), 7–60, <https://doi.org/10.5209/rev_REMA.2008.v21.n1.16426>: Problems 2 and 3; read in the copy at <http://kaltonmemorial.missouri.edu/assets/docs/rmc2008.pdf>.
- OpenAI, *Bi-Lipschitz Absorption of $c_0$ Without a Linear Copy of $c_0$* (26 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Bi-Lipschitz-Absorption-of-c0-Without-a-Linear-Copy-of-c0-September-26-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
