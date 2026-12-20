# Feedback transfers lie in the geometric border

Use the feedback transfers of [binary feedback systems and feedback transfers](binary-feedback-systems-and-feedback-transfers.md) and the geometric border of [geometric border of feedback transfers](geometric-border-of-feedback-transfers.md).

**Theorem.** Let $K$ be a field, $I$ and $O$ finite sets, $M\in K^{O\times I}$ and $S$ a natural. If $M$ is a feedback transfer with at most $S$ states, then $M$ is in the geometric border with at most $S$ states.

## Depends on

- [Binary feedback systems and feedback transfers](binary-feedback-systems-and-feedback-transfers.md)
- [Geometric border of feedback transfers](geometric-border-of-feedback-transfers.md)

## Proof depends on

None.

## Proof outline

The image of $M$ over $\overline K$ is the transfer of the same system with its coefficients mapped to $\overline K$, which is still regular, so a polynomial vanishing at all feedback transfers over $\overline K$ with at most $S$ states vanishes there.

## Sources

- OpenAI, complete Lean proof [`FeedbackAtMost.geometricBorder`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/FeedbackBorder.lean#L96-L99). It is part of the proof of `batchedFourierComplexity`, which the repository's [formalization catalogue](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml#L1331-L1333) and [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.json) check with only the axioms `propext`, `Quot.sound` and `Classical.choice`.
