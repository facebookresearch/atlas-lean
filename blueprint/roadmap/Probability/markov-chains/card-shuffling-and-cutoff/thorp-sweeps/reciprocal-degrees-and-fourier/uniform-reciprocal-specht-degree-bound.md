# Uniform bound on reciprocal Specht degree sums

For each positive integer $n$ and partition $\lambda\vdash n$, let $D_\lambda$ be the complex dimension of the span of the translates of the column-alternating base row tabloid of shape $\lambda$ under $S_n$. The sequence

$$
A_n=\sum_{\lambda\vdash n}D_\lambda^{-1}\qquad(n\ge 1)
$$

is bounded above. With $C_1=\sup_{m\ge 1}A_m$, one has $A_n\le C_1$ for every $n\ge 1$.

## Depends on

- [Tabloid Specht modules and all-copy subgroups on occupied boards](../occupied-board-specht-model.md)

## Proof depends on

- [Complex Specht modules and their character degrees](specht-polytabloid-character-degrees.md)
- [Inverse-power sum of symmetric-group character degrees](symmetric-group-inverse-character-degrees.md)

## Expansion

Record the passage from the $s=1$ asymptotic to boundedness for all positive sizes, including the finitely many initial sizes, and record the supremum comparison.

## Sources

- M. W. Liebeck and A. Shalev, *Fuchsian groups, coverings of Riemann surfaces, subgroup growth, random quotients and random walks*, *J. Algebra* 276 (2004), 552–601, [DOI](https://doi.org/10.1016/S0021-8693(03)00515-5). [Authors’ copy](https://www.ma.imperial.ac.uk/~mwl/fuchs.pdf#page=16), Theorem 2.6 (p. 16), for the inverse-power asymptotic in character-degree form.
- OpenAI, the boundedness and supremum clauses of [`OAI.Thorp.Current.first_reciprocal_main`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/ThorpShuffle/FirstMain.lean#L13-L33). The [pinned challenge](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpFirstReciprocal.lean#L185-L208) defines the tabloid degree and `C1`, the real `sSup` over positive sizes. The [comparator and kernel record](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json#L15262) checks that Lean statement at `fd4aeeb2`, not the passage from Liebeck–Shalev's theorem.
- OpenAI, [*Optimal-order mixing of the Thorp shuffle*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Optimal-order-mixing-of-the-Thorp-shuffle-September-26-2026/paper.pdf), September 26, 2026, Lemma 5.1, equation (5.1) (p. 9). The source is an unrefereed preprint.
