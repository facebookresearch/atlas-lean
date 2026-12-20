# Gate upper bound for batched Fourier transforms

Use the gate complexity $s(\cdot)$ of [binary linear circuits and gate complexity](binary-linear-circuits-and-gate-complexity.md) and the [Fourier blocks and batch matrices](fourier-blocks-and-batch-matrices.md).

**Theorem.** For every real $\varepsilon>0$ there is a real $C>0$ such that for all naturals $n\ge2$ and $J$, every field $K$ and all Fourier blocks $F_1,\dots,F_J$ of order $n$ over $K$, the batch matrix $T$ satisfies

$$
s(T)\le C\,Jn\,(1+\log_2 n)^{1/2+\varepsilon}.
$$

The constant $C$ depends only on $\varepsilon$, not on $J$, $K$, the groups or the directions.

## Depends on

- [Binary linear circuits and gate complexity](binary-linear-circuits-and-gate-complexity.md)
- [Fourier blocks and batch matrices](fourier-blocks-and-batch-matrices.md)

## Proof depends on

- [Some circuit with the least gate count realizes the matrix](gate-complexity-is-attained.md)
- [Gate complexity is invariant under relabelling rows and columns](gate-complexity-is-invariant-under-reindexing.md)
- [Circuits for blocks give a circuit for their block-diagonal sum](circuits-for-blocks-give-a-circuit-for-their-block-diagonal-sum.md)
- [Finite abelian Fourier complexity and geometric-border feedback lower bound](finite-abelian-fourier-complexity-and-feedback-border.md), for its upper bound: one $C$ for each $\varepsilon$ bounds the gate complexity of both the forward and the normalized inverse transform of every group of order $n\ge2$ over every admissible field by $Cn(1+\log_2 n)^{1/2+\varepsilon}$.

## Proof outline

The matrix $T_j$ of block $j$ is its group's forward or inverse transform with rows and columns renumbered, so by reindexing invariance it has that transform's gate complexity, at most $Cn(1+\log_2 n)^{1/2+\varepsilon}$. Some circuit with $s(T_j)$ gates realizes $T_j$, and the batch matrix is the block-diagonal sum of $T_1,\dots,T_J$ with its rows and columns relabelled, so running these circuits side by side gives $s(T)\le\sum_j s(T_j)\le CJn(1+\log_2 n)^{1/2+\varepsilon}$.

## Sources

- OpenAI, complete Lean proof [`batchFourier_upper`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/BatchedUpper.lean#L12-L37), from [`fourierComplexity_upper`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/CompanionUpper.lean#L29-L36), [`complexity_reindex`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/CircuitReindex.lean#L173-L179) and [`complexity_batchMatrix_le_sum`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/Batched.lean#L60-L63), which applies [`RealizableAtMost.blockDiagonal'`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/CircuitParallel.lean#L81-L84) to the blocks through [`RealizableAtMost.blockDiagonal_family`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/CircuitParallel.lean#L106-L111). It is part of the proof of `batchedFourierComplexity`, which the repository's [formalization catalogue](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml#L1331-L1333) and [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.json) check with only the axioms `propext`, `Quot.sound` and `Classical.choice`.
