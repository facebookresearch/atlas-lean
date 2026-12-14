# Circuits give feedback transfers with as many states as gates

Use the circuits of [binary linear circuits and gate complexity](binary-linear-circuits-and-gate-complexity.md) and the feedback transfers of [binary feedback systems and feedback transfers](binary-feedback-systems-and-feedback-transfers.md).

**Theorem.** Let $K$ be a field, $I$ and $O$ finite sets, $M\in K^{O\times I}$ and $S$ a natural. If a circuit with at most $S$ gates realizes $M$, then $M$ is a feedback transfer with at most $S$ states.

## Depends on

- [Binary linear circuits and gate complexity](binary-linear-circuits-and-gate-complexity.md)
- [Binary feedback systems and feedback transfers](binary-feedback-systems-and-feedback-transfers.md)

## Proof depends on

None.

## Proof outline

Give each gate a state whose equation is that gate and keep the readouts. Each gate reads only inputs and earlier gates, so for each input the equations have exactly one solution, the values the circuit computes: the system is regular and its transfer is the matrix the circuit realizes.

## Sources

- OpenAI, complete Lean proof [`RealizableAtMost.feedback`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/CircuitToFeedback.lean#L61-L64). It is part of the proof of `batchedFourierComplexity`, which the repository's [formalization catalogue](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml#L1331-L1333) and [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.json) check with only the axioms `propext`, `Quot.sound` and `Classical.choice`.
