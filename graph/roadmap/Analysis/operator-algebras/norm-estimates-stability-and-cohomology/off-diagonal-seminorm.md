# Off-diagonal seminorm of a von Neumann algebra

Let $H$ be any complex Hilbert space, $M\subseteq\mathcal B(H)$ a unital von Neumann algebra and $T\in\mathcal B(H)$. The off-diagonal seminorm at $T$ is

$$
\alpha_M(T)=\sup\{\|(1-e)Te\|:e\in M',\ e=e^*=e^2\}.
$$

Here $M'$ is the commutant of $M$, $1$ is the identity on $H$ and the norm is the operator norm.

## Depends on

- [Orthogonal projections in the commutant](projections-in-the-commutant.md)
- [Bounded linear operators and their norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Sources

- [*Kadison’s similarity theorem through uniform derivation estimates*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Kadisons-similarity-theorem-through-uniform-derivation-estimates-September-23-2026/paper.pdf), preprint of 23 September 2026, Corollary 1.3, p. 2.
- [Challenge: off-diagonal seminorm](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/KadisonSimilarity.lean#L84-L89). [`offDiagonalSeminorm`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/KadisonSimilarity/Representation/Amplification.lean#L195-L198).
