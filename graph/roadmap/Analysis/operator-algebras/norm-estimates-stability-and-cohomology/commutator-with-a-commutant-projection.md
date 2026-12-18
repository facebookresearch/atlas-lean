# Commutators with commutant projections

Let $H$ be any complex Hilbert space, $M\subseteq\mathcal B(H)$ a unital von Neumann algebra and $T\in\mathcal B(H)$. Write $\alpha_M(T)=\sup_e\|(1-e)Te\|$, where $e$ ranges over the orthogonal projections in the commutant $M'$. For every such projection $p$,

$$
\|Tp-pT\|\le\alpha_M(T).
$$

## Depends on

- [Orthogonal projections in the commutant](projections-in-the-commutant.md)
- [Off-diagonal seminorm of a von Neumann algebra](off-diagonal-seminorm.md)

## Sources

- [*Kadison’s similarity theorem through uniform derivation estimates*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Kadisons-similarity-theorem-through-uniform-derivation-estimates-September-23-2026/paper.pdf), preprint of 23 September 2026, §7.5, proof of Corollary 1.3, p. 29.
- [Challenge: projections and compression norms](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/KadisonSimilarity.lean#L84-L89). [`norm_commutator_projection_le_offDiagonal`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/KadisonSimilarity/Representation/ProjectionCommutators.lean#L110-L116) is used in [`norm_commutator_spectralStep_le`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/KadisonSimilarity/Representation/SpectralSteps.lean#L46-L61).
- [Comparator targets and allowed axioms](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/KadisonSimilarity.json#L1-L15); [kernel record for `KadisonSimilarity`](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json#L7789-L7823) ([release and check criteria](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json#L1-L8)).
