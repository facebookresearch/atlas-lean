# Approximating self-adjoint operators by sums of projections

Let $P$ be a unital von Neumann algebra on a complex Hilbert space $H$ and let $A=A^*\in P$. For every $\delta>0$ there are an integer $n\ge 0$, real numbers $r,c_1,\ldots,c_n$ and orthogonal projections $e_1,\ldots,e_n\in P$ such that

$$
\left\|A-\left(r1+\sum_{j=1}^n c_je_j\right)\right\|\le\delta,
\qquad \sum_{j=1}^n|c_j|\le 2\|A\|.
$$

The $e_j$ are self-adjoint idempotents, not required to be mutually orthogonal. The norm is the operator norm, $1$ is the identity and empty sums are zero. The coefficient bound does not include $r$.

## Depends on

- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Bounded linear operators and their norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Hilbert space adjoint](../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)

## Expansion

Break down the binary approximation into the projection onto the closure of the range of the positive part, the residual norm bound at each step and the bound on the sum of the coefficients.

## Sources

- [*Kadison’s similarity theorem through uniform derivation estimates*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Kadisons-similarity-theorem-through-uniform-derivation-estimates-September-23-2026/paper.pdf), preprint of 23 September 2026, §7.5, proof of Corollary 1.3, p. 29, spectral approximation of self-adjoint contractions.
- [Challenge: setting of the distance estimate](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/KadisonSimilarity.lean#L84-L94). The precise approximation is [`SpectralStepApproximation`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/KadisonSimilarity/Representation/SpectralSteps.lean#L27-L35), proved by [`spectralStepApproximation`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/KadisonSimilarity/Representation/SpectralStepDischarge.lean#L295-L312) and used in [`universalHyperreflexivity_of_published`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/KadisonSimilarity/ConditionalMain.lean#L90-L95).
- [Comparator targets and allowed axioms](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/KadisonSimilarity.json#L1-L15); [kernel record for `KadisonSimilarity`](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json#L7789-L7823) ([release and check criteria](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json#L1-L8)).
