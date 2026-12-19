# Scalar commutator norm bounded by off-diagonal compressions

Let $H$ be any complex Hilbert space, $M\subseteq\mathcal B(H)$ a unital von Neumann algebra and $T\in\mathcal B(H)$. Write $\alpha_M(T)=\sup_e\|(1-e)Te\|$, where $e$ ranges over the orthogonal projections in the commutant $M'$. The norm of $a\mapsto Ta-aT$ on $M'$ satisfies

$$
g_{M'}(T)=\sup_{a\in M',\ \|a\|\le1}\|Ta-aT\|\le4\alpha_M(T).
$$

## Depends on

- [Off-diagonal seminorm of a von Neumann algebra](off-diagonal-seminorm.md)
- [Scalar norm of an inner derivation](scalar-commutator-norm.md)

## Proof depends on

- [Commutators with self-adjoint elements of the commutant](commutator-with-a-self-adjoint-element.md)

## Sources

- [*Kadison’s similarity theorem through uniform derivation estimates*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Kadisons-similarity-theorem-through-uniform-derivation-estimates-September-23-2026/paper.pdf), preprint of 23 September 2026, §7.5, proof of Corollary 1.3, p. 29.
- [Challenge: scalar norm and commutant projections](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/KadisonSimilarity.lean#L62-L89). [`scalarCommutatorNorm_le_four_of_spectralSteps`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/KadisonSimilarity/Representation/SpectralSteps.lean#L96-L112) uses [`scalarCommutatorNorm_le_four_of_selfAdjoint`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/KadisonSimilarity/Representation/ProjectionCommutators.lean#L120-L145) with the approximation supplied in [`universalHyperreflexivity_of_published`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/KadisonSimilarity/ConditionalMain.lean#L90-L95).
- [Comparator targets and allowed axioms](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/KadisonSimilarity.json#L1-L15); [kernel record for `KadisonSimilarity`](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json#L7789-L7823) ([release and check criteria](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json#L1-L8)).
