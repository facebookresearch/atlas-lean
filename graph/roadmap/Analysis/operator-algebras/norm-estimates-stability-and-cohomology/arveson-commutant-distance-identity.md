# Arveson’s commutant-distance identity

Let $H$ be any complex Hilbert space, $M\subseteq\mathcal B(H)$ a unital von Neumann algebra and $T\in\mathcal B(H)$. Write $M'$ for the commutant of $M$. The completely bounded norm $b_{M'}(T)$ of $a\mapsto Ta-aT$ on $M'$, taken over finite matrix amplifications with their Hilbert space operator norms, satisfies

$$
b_{M'}(T)=2\operatorname{dist}(T,M)=2\inf_{S\in M}\|T-S\|.
$$

## Depends on

- [Completely bounded norm of an inner derivation](complete-commutator-norm.md)
- [Bounded linear operators and their norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Double commutant characterization of von Neumann algebras](../von-neumann-algebras/von-neumann-bicommutant-theorem/von-neumann-double-commutant-tfae.md)

## Expansion

Separate the estimate from above on each matrix ball from the reverse estimate using a bounded implementer of the derivation on the commutant. Track the factor of two and the passage to the infimum.

## Sources

- [*Kadison’s similarity theorem through uniform derivation estimates*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Kadisons-similarity-theorem-through-uniform-derivation-estimates-September-23-2026/paper.pdf), preprint of 23 September 2026, §7.5, proof of Corollary 1.3, p. 29.
- [Challenge: matrix action and distance](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/KadisonSimilarity.lean#L40-L94). [`ArvesonDistanceFormula`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/KadisonSimilarity/Hyperreflexivity.lean#L25-L34) is proved by [`arvesonDistanceFormula`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/KadisonSimilarity/Similarity/ArvesonDischarge.lean#L21-L68) and used in [`universalHyperreflexivity_of_published`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/KadisonSimilarity/ConditionalMain.lean#L90-L95).
- [Comparator targets and allowed axioms](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/KadisonSimilarity.json#L1-L15); [kernel record for `KadisonSimilarity`](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json#L7789-L7823) ([release and check criteria](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json#L1-L8)).
