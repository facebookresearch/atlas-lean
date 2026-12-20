# Joint error border with rank and support budgets

Use the feedback transfers of [binary feedback systems and feedback transfers](binary-feedback-systems-and-feedback-transfers.md). Let $K$ be a field with algebraic closure $\overline K$, and $I$ and $O$ finite sets.

**Definition.** For a natural $S$ and reals $r$ and $t$, a matrix $M\in K^{O\times I}$ is in the *joint error border with at most $S$ states, rank budget $r$ and support budget $t$* if every polynomial with coefficients in $\overline K$ and one variable for each entry of an $O\times I$ matrix that vanishes at every sum $A'+R'+Z'$ of $O\times I$ matrices over $\overline K$, where $A'$ is a feedback transfer over $\overline K$ with at most $S$ states, $\operatorname{rank}R'\le r$ and $Z'$ has at most $t$ nonzero entries, also vanishes at the image of $M$ in $\overline K^{O\times I}$.

The rank and the number of nonzero entries are those of the whole $O\times I$ matrix, and the closure is of the set of all such sums, not of each term separately.

## Depends on

- [Binary feedback systems and feedback transfers](binary-feedback-systems-and-feedback-transfers.md)

## Proof depends on

None.

## Sources

- OpenAI, [entry counts and the joint error border](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.lean#L275-L290), among the definitions of the [pinned statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.lean#L294-L311) of `batchedFourierComplexity`.
