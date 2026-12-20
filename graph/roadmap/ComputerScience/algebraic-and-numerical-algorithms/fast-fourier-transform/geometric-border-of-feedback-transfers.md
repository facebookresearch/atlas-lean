# Geometric border of feedback transfers

Use the feedback transfers of [binary feedback systems and feedback transfers](binary-feedback-systems-and-feedback-transfers.md). Let $K$ be a field with algebraic closure $\overline K$, and $I$ and $O$ finite sets.

**Definition.** A matrix $M\in K^{O\times I}$ is in the *geometric border with at most $S$ states* if every polynomial with coefficients in $\overline K$ and one variable for each entry of an $O\times I$ matrix that vanishes at every feedback transfer over $\overline K$ with at most $S$ states also vanishes at the image of $M$ in $\overline K^{O\times I}$. That is, the image of $M$ lies in the Zariski closure of these feedback transfers.

## Depends on

- [Binary feedback systems and feedback transfers](binary-feedback-systems-and-feedback-transfers.md)

## Proof depends on

None.

## Sources

- OpenAI, [the geometric border with at most $S$ states](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.lean#L192-L198), among the definitions of the [pinned statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.lean#L294-L311) of `batchedFourierComplexity`.
