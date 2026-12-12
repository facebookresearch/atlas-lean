# Gate complexity under reindexing and of a batch

Use the gate complexity $s(\cdot)$, Fourier blocks and batch matrices of [batched Fourier transforms and the joint error border](batched-fourier-transforms-and-the-joint-error-border.md). Let $K$ be a field.

1. Let $I,I',O,O'$ be finite sets, $e:O\to O'$ and $f:I\to I'$ bijections, and $M\in K^{O\times I}$. The matrix $M'\in K^{O'\times I'}$ with $M'_{e(o),f(i)}=M_{o,i}$ has $s(M')=s(M)$.
2. Let $B_1,\dots,B_J$ be Fourier blocks of order $n$ over $K$, with matrices $T_1,\dots,T_J$ and batch matrix $T$. Then $s(T)\le\sum_{j=1}^J s(T_j)$.

## Depends on

- [Batched Fourier transforms and the joint error border](batched-fourier-transforms-and-the-joint-error-border.md)

## Proof depends on

None.

## Proof sketch

Relabelling the inputs and the readouts of a circuit for $M$ by $e$ and $f$ gives a circuit with the same gates for $M'$, and the inverse bijections go back. For a batch, run circuits for $T_1,\dots,T_J$ side by side, each reading the inputs of its own block; their gate counts add and every output of a block reads its own circuit.

## Sources

- OpenAI, complete Lean proofs [`complexity_reindex`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/CircuitReindex.lean#L173-L179) (item 1, stated there over any semiring) and [`complexity_batchMatrix_le_sum`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/Batched.lean#L60-L63) (item 2). Both are used in [`batchFourier_upper`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/BatchedUpper.lean#L12-L37), part of the proof of `batchedFourierComplexity`, which the repository's [formalization catalogue](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml#L1331-L1333) and [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.json) check with only the axioms `propext`, `Quot.sound` and `Classical.choice`.
