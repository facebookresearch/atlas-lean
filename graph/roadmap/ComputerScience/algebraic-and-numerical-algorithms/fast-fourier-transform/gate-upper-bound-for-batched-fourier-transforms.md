# Gate upper bound for batched Fourier transforms

Use the gate complexity $s(\cdot)$, Fourier blocks and batch matrices of [batched Fourier transforms and the joint error border](batched-fourier-transforms-and-the-joint-error-border.md).

**Theorem.** For every real $\varepsilon>0$ there is a real $C>0$ such that for all naturals $n\ge2$ and $J$, every field $K$ and all Fourier blocks $B_1,\dots,B_J$ of order $n$ over $K$, the batch matrix $T$ satisfies

$$
s(T)\le C\,Jn\,(1+\log_2 n)^{1/2+\varepsilon}.
$$

The constant $C$ depends only on $\varepsilon$, not on $J$, $K$, the groups or the directions.

## Depends on

- [Batched Fourier transforms and the joint error border](batched-fourier-transforms-and-the-joint-error-border.md)

## Proof depends on

- [Gate complexity under reindexing and of a batch](gate-complexity-under-reindexing-and-batching.md)
- [Finite abelian Fourier complexity and geometric-border feedback lower bound](finite-abelian-fourier-complexity-and-feedback-border.md), for its upper bound: one $C$ for each $\varepsilon$ bounds the gate complexity of both the forward and the normalized inverse transform of every group of order $n\ge2$ over every admissible field by $Cn(1+\log_2 n)^{1/2+\varepsilon}$.

## Proof outline

The matrix of a block is its group's forward or inverse transform with rows and columns renumbered, so it has that transform's gate complexity, at most $Cn(1+\log_2 n)^{1/2+\varepsilon}$. The gate complexity of the batch is at most the sum over the $J$ blocks.

## Sources

- OpenAI, complete Lean proof [`batchFourier_upper`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/BatchedUpper.lean#L12-L37), from [`fourierComplexity_upper`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/CompanionUpper.lean#L29-L36). It is part of the proof of `batchedFourierComplexity`, which the repository's [formalization catalogue](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml#L1331-L1333) and [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.json) check with only the axioms `propext`, `Quot.sound` and `Classical.choice`.
