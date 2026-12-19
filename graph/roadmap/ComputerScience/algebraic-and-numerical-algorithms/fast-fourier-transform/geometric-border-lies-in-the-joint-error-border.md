# The geometric border lies in the joint error border

Use the geometric border of [geometric border of feedback transfers](geometric-border-of-feedback-transfers.md) and the joint error border of [joint error border with rank and support budgets](joint-error-border-with-rank-and-support-budgets.md).

**Theorem.** Let $K$ be a field, $I$ and $O$ finite sets, $M\in K^{O\times I}$, $S$ a natural and $r,t\ge0$ reals. If $M$ is in the geometric border with at most $S$ states, then $M$ is in the joint error border with at most $S$ states, rank budget $r$ and support budget $t$.

## Depends on

- [Geometric border of feedback transfers](geometric-border-of-feedback-transfers.md)
- [Joint error border with rank and support budgets](joint-error-border-with-rank-and-support-budgets.md)

## Proof depends on

None.

## Proof outline

A polynomial that vanishes at every sum $A'+R'+Z'$ vanishes in particular at the sums with $R'=Z'=0$, which are allowed because $r,t\ge0$, that is, at every feedback transfer with at most $S$ states; by the geometric border it vanishes at the image of $M$.

## Sources

- OpenAI, complete Lean proof [`GeometricBorderAtMost.jointError`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/Batched.lean#L89-L96). It is part of the proof of `batchedFourierComplexity`, which the repository's [formalization catalogue](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml#L1331-L1333) and [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.json) check with only the axioms `propext`, `Quot.sound` and `Classical.choice`.
