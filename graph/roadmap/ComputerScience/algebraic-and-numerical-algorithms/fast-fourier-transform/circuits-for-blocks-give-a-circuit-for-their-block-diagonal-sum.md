# Circuits for blocks give a circuit for their block-diagonal sum

Use the circuits of [binary linear circuits and gate complexity](binary-linear-circuits-and-gate-complexity.md).

**Theorem.** Let $K$ be a field and $\Lambda$ a finite set, and for each $k\in\Lambda$ let $I_k$ and $O_k$ be finite sets and $M_k\in K^{O_k\times I_k}$ a matrix realized by a circuit with at most $s_k$ gates. Then the block-diagonal matrix with rows indexed by the pairs $(k,o)$, $o\in O_k$, columns by the pairs $(k,i)$, $i\in I_k$, entry $(M_k)_{o,i}$ at $((k,o),(k,i))$ and zero entries elsewhere is realized by a circuit with at most $\sum_{k\in\Lambda}s_k$ gates.

## Depends on

- [Binary linear circuits and gate complexity](binary-linear-circuits-and-gate-complexity.md)

## Proof depends on

None.

## Proof outline

Run the circuits for the blocks side by side, each reading the inputs of its own block: their gate counts add, and every output of a block reads its own circuit.

## Sources

- OpenAI, complete Lean proof [`RealizableAtMost.blockDiagonal'`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/CircuitParallel.lean#L81-L84). It is part of the proof of `batchedFourierComplexity`, which the repository's [formalization catalogue](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml#L1331-L1333) and [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.json) check with only the axioms `propext`, `Quot.sound` and `Classical.choice`.
