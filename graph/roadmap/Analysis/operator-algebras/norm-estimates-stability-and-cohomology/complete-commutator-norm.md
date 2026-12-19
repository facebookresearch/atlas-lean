# Completely bounded norm of an inner derivation

Let $P$ be a unital von Neumann algebra on a complex Hilbert space $H$ and $T\in\mathcal B(H)$. For $n\ge 0$ an integer, let $T^{(n)}$ act by $T$ on each coordinate of the Hilbert direct sum $H^n$. A matrix $X=(X_{ij})\in M_n(P)$ acts by $(X\xi)_i=\sum_j X_{ij}\xi_j$. Define the completely bounded norm of $a\mapsto Ta-aT$ on $P$ by the extended nonnegative supremum

$$
b_P(T)=\sup_{n\ge 0}\ \sup_{X\in M_n(P),\ \|X\|\le 1}
\|T^{(n)}X-XT^{(n)}\|.
$$

The norms are operator norms on $H^n$, with $H^0$ the zero space.

## Depends on

- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Bounded linear operators and their norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Finite Hilbert direct sum](../../hilbert-spaces/hilbert-direct-sum-finite.md)

## Sources

- [*Kadison’s similarity theorem through uniform derivation estimates*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Kadisons-similarity-theorem-through-uniform-derivation-estimates-September-23-2026/paper.pdf), preprint of 23 September 2026, Theorem 1.2, p. 2, and §7.5, proof of Corollary 1.3, p. 29.
- [Challenge: finite amplifications and matrix action](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/KadisonSimilarity.lean#L40-L53). [`completeCommutatorNorm`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/KadisonSimilarity/Hyperreflexivity.lean#L25-L28).
