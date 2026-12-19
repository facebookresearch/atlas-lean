# A fixed constant for all matrix commutator estimates

Let $P$ be a unital von Neumann algebra on a complex Hilbert space $H$ and $T\in\mathcal B(H)$. Set

$$
R=4\sqrt{2},\qquad L=(1+4R)^2,\qquad K=6\pi^2(1+4L),
$$

$$
F=\max\{3K+2,1+2R,2\},\qquad C=3F+2.
$$

For every integer $n\ge0$ and every $X\in M_n(P)$ acting by matrix multiplication on the Hilbert direct sum $H^n$,

$$
\|T^{(n)}X-XT^{(n)}\|\le Cg_P(T)\|X\|.
$$

Here $T^{(n)}$ acts diagonally by $T$, $H^0$ is the zero space and $g_P(T)$ is the supremum of $\|Ta-aT\|$ over contractions $a\in P$. All norms are operator norms. There is no separability assumption.

## Depends on

- [Scalar norm of an inner derivation](scalar-commutator-norm.md)
- [Finite Hilbert direct sum](../../hilbert-spaces/hilbert-direct-sum-finite.md)

## Expansion

Keep the numerical bounds in the factor cases, the estimate after central decomposition and the passage to arbitrary Hilbert spaces separate. The [existential matrix estimate](uniform-matrix-commutator-bound.md) alone does not specify $C$.

## Sources

- [*Kadison’s similarity theorem through uniform derivation estimates*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Kadisons-similarity-theorem-through-uniform-derivation-estimates-September-23-2026/paper.pdf), preprint of 23 September 2026, Theorem 1.2, p. 2, (5), (9), (17) and (38), pp. 4, 5, 8 and 25, and §§7.1–7.3, pp. 25–27.
- [Challenge: estimate with a parameter](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/KadisonSimilarity.lean#L67-L77). [`uniformCommutatorEstimate_of_published`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/KadisonSimilarity/ConditionalMain.lean#L47-L56) with the inputs in [`uniformCommutatorEstimate`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/KadisonSimilarity/UnconditionalMain.lean#L15-L16) gives the [specified constant](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/KadisonSimilarity.lean#L100-L104). The same application occurs in [`universalHyperreflexivity_of_published`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/KadisonSimilarity/ConditionalMain.lean#L90-L95).
- [Comparator targets and allowed axioms](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/KadisonSimilarity.json#L1-L15); [kernel record for `KadisonSimilarity`](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json#L7789-L7823) ([release and check criteria](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json#L1-L8)).
