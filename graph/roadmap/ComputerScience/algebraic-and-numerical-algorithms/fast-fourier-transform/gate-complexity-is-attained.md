# Some circuit with the least gate count realizes the matrix

Use the circuits and gate complexity $s(\cdot)$ of [binary linear circuits and gate complexity](binary-linear-circuits-and-gate-complexity.md).

**Theorem.** Let $K$ be a field, $I$ and $O$ finite sets and $M\in K^{O\times I}$. Some circuit with $s(M)$ gates realizes $M$.

## Depends on

- [Binary linear circuits and gate complexity](binary-linear-circuits-and-gate-complexity.md)

## Proof depends on

None.

## Proof outline

Some circuit realizes $M$ (one with $|O|\cdot|I|$ gates computes each output as a chain of binary sums of scaled inputs), so the set of gate counts of circuits realizing $M$ is nonempty and its least element is attained.

## Sources

- OpenAI, complete Lean proof [`realizableAtMost_complexity`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/Circuit.lean#L156-L159). It is part of the proof of `batchedFourierComplexity`, which the repository's [formalization catalogue](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml#L1331-L1333) and [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.json) check with only the axioms `propext`, `Quot.sound` and `Classical.choice`.
