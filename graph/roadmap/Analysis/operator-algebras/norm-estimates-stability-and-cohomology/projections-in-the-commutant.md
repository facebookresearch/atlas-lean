# Orthogonal projections in the commutant

Let $H$ be a complex Hilbert space and $M$ a unital von Neumann algebra of bounded linear operators on $H$. Its commutant $M'$ consists of the bounded linear operators commuting with every element of $M$. A *commutant projection* of $M$ is an operator $e\in M'$ with $e^*=e$ and $e^2=e$. Neither the zero operator nor the identity is excluded.

## Depends on

- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Bounded linear operators and their norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Hilbert space adjoint](../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)

## Sources

- [*Kadison’s similarity theorem through uniform derivation estimates*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Kadisons-similarity-theorem-through-uniform-derivation-estimates-September-23-2026/paper.pdf), preprint of 23 September 2026, Corollary 1.3, p. 2.
- [Challenge: commutant projections](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/KadisonSimilarity.lean#L84-L85). [`CommutantProjection`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/KadisonSimilarity/Representation/Amplification.lean#L192-L193).
- Mathlib, [`VonNeumannAlgebra`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/VonNeumannAlgebra/Basic.lean#L70-L73) and [its commutant](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/VonNeumannAlgebra/Basic.lean#L125-L137).
