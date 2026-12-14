# The joint error border grows with its budgets

Use the joint error border of [joint error border with rank and support budgets](joint-error-border-with-rank-and-support-budgets.md).

**Theorem.** Let $K$ be a field, $I$ and $O$ finite sets, $M\in K^{O\times I}$, $S$ a natural and $r\le r'$ and $t\le t'$ reals. If $M$ is in the joint error border with at most $S$ states, rank budget $r$ and support budget $t$, then it is in the joint error border with at most $S$ states, rank budget $r'$ and support budget $t'$.

## Depends on

- [Joint error border with rank and support budgets](joint-error-border-with-rank-and-support-budgets.md)

## Proof depends on

None.

## Proof outline

The sums allowed with budgets $r$ and $t$ are among those allowed with $r'$ and $t'$, so a polynomial vanishing at all of the latter vanishes at all of the former, hence at the image of $M$.

## Sources

- OpenAI, complete Lean proof [`JointErrorBorderAtMost.mono`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/Batched.lean#L83-L87). It is part of the proof of `batchedFourierComplexity`, which the repository's [formalization catalogue](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml#L1331-L1333) and [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.json) check with only the axioms `propext`, `Quot.sound` and `Classical.choice`.
