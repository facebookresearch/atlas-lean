# Scalar norm of an inner derivation

Let $P$ be a unital von Neumann algebra on a complex Hilbert space $H$ and $T\in\mathcal B(H)$. The scalar commutator norm $g_P(T)$ is the operator norm of the linear map $P\to\mathcal B(H)$ given by $a\mapsto Ta-aT$, with both spaces carrying the operator norm:

$$
g_P(T)=\sup\{\|Ta-aT\|:a\in P,\ \|a\|\le 1\}.
$$

## Depends on

- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Bounded linear operators and their norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Sources

- [*Kadison’s similarity theorem through uniform derivation estimates*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Kadisons-similarity-theorem-through-uniform-derivation-estimates-September-23-2026/paper.pdf), preprint of 23 September 2026, display before Theorem 1.2, p. 2.
- [Challenge: inner derivation and restricted norm](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/KadisonSimilarity.lean#L55-L65). [`scalarCommutatorNorm`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/KadisonSimilarity/Representation/Amplification.lean#L104-L109).
