# Commutators with self-adjoint elements of the commutant

Let $H$ be any complex Hilbert space, $M\subseteq\mathcal B(H)$ a unital von Neumann algebra and $T\in\mathcal B(H)$. Write $\alpha_M(T)=\sup_e\|(1-e)Te\|$, where $e$ ranges over the orthogonal projections in the commutant $M'$. For every $A\in M'$ with $A=A^*$,

$$
\|TA-AT\|\le 2\alpha_M(T)\|A\|.
$$

## Depends on

- [Off-diagonal seminorm of a von Neumann algebra](off-diagonal-seminorm.md)
- [Hilbert space adjoint](../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)

## Proof depends on

- [Commutators with commutant projections](commutator-with-a-commutant-projection.md)
- [Approximating self-adjoint operators by sums of projections](projection-approximation-with-bounded-coefficients.md)

## Sources

- [*Kadison’s similarity theorem through uniform derivation estimates*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Kadisons-similarity-theorem-through-uniform-derivation-estimates-September-23-2026/paper.pdf), preprint of 23 September 2026, §7.5, proof of Corollary 1.3, p. 29.
- [Challenge: off-diagonal seminorm](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/KadisonSimilarity.lean#L84-L89). [`norm_commutator_selfAdjoint_of_spectralSteps`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/KadisonSimilarity/Representation/SpectralSteps.lean#L65-L94) uses the approximation supplied in [`universalHyperreflexivity_of_published`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/KadisonSimilarity/ConditionalMain.lean#L90-L95).
- [Comparator targets and allowed axioms](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/KadisonSimilarity.json#L1-L15); [kernel record for `KadisonSimilarity`](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json#L7789-L7823) ([release and check criteria](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json#L1-L8)).
