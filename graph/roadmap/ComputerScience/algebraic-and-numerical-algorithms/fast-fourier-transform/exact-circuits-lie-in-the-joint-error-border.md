# Exact circuits and feedback transfers lie in the joint error border

Use the circuits, feedback transfers and borders of [batched Fourier transforms and the joint error border](batched-fourier-transforms-and-the-joint-error-border.md). Let $K$ be a field, $I$ and $O$ finite sets, $M\in K^{O\times I}$, $S$ a natural number and $r,r',t,t'$ reals.

1. Some circuit with $s(M)$ gates realizes $M$.
2. If a circuit with at most $S$ gates realizes $M$, then $M$ is a feedback transfer with at most $S$ states.
3. If $M$ is a feedback transfer with at most $S$ states, then $M$ is in the geometric border with at most $S$ states.
4. If $M$ is in the geometric border with at most $S$ states and $r\ge0$, $t\ge0$, then $M$ is in the joint error border with at most $S$ states, rank budget $r$ and support budget $t$.
5. If $M$ is in the joint error border with at most $S$ states, rank budget $r$ and support budget $t$, and $r\le r'$ and $t\le t'$, then it is in the joint error border with at most $S$ states, rank budget $r'$ and support budget $t'$.

In particular, for all $r,t\ge0$, every $M$ is in the joint error border with at most $s(M)$ states, rank budget $r$ and support budget $t$.

## Depends on

- [Batched Fourier transforms and the joint error border](batched-fourier-transforms-and-the-joint-error-border.md)

## Proof depends on

None.

## Proof outline

Some circuit realizes $M$, so the least gate count is attained. For a circuit, give each gate a state whose equation is that gate and keep the readouts: for each input the equations have exactly one solution, the values the circuit computes, so the system is regular and its transfer is the circuit's matrix. The image over $\overline K$ of a feedback transfer is the transfer of the same system with its coefficients mapped to $\overline K$, so a polynomial vanishing on all transfers over $\overline K$ vanishes there. Taking $B'=Z'=0$ gives the joint error border from the geometric border, and larger budgets allow more sums.

## Sources

- OpenAI, complete Lean proofs [`realizableAtMost_complexity`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/Circuit.lean#L156-L159) (item 1), [`RealizableAtMost.feedback`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/CircuitToFeedback.lean#L61-L64) (item 2), [`FeedbackAtMost.geometricBorder`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/FeedbackBorder.lean#L96-L99) (item 3), and [`JointErrorBorderAtMost.mono` and `GeometricBorderAtMost.jointError`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/Batched.lean#L82-L96) (items 5 and 4). They are part of the proof of `batchedFourierComplexity`, which the repository's [formalization catalogue](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml#L1331-L1333) and [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.json) check against its [pinned statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.lean#L294-L311) with only the axioms `propext`, `Quot.sound` and `Classical.choice`.
