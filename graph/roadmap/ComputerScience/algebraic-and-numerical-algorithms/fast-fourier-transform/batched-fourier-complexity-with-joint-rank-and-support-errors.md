# Batched Fourier complexity with joint rank and support errors

Use the gate complexity $s(\cdot)$ of [binary linear circuits and gate complexity](binary-linear-circuits-and-gate-complexity.md), the [Fourier blocks and batch matrices](fourier-blocks-and-batch-matrices.md) and the [joint error border with rank and support budgets](joint-error-border-with-rank-and-support-budgets.md).

**Theorem.** There are absolute reals $c,\beta,\eta>0$ such that for each real $\varepsilon>0$ some $C>0$ has the following property. Let $J\ge1$ and $n\ge2$ be naturals, $K$ a field, and $T$ the batch matrix of Fourier blocks $F_1,\dots,F_J$ of order $n$ over $K$; the groups and the directions may differ from block to block, and gates may mix wires across all blocks. Put $h=Jn$ and $\lambda=\sqrt{\log_2 n}$. Then

$$
c h\lambda\le s(T)\le C h(1+\log_2 n)^{1/2+\varepsilon}.
$$

Moreover, for each natural $S$, if $T$ is in the joint error border with at most $S$ states, rank budget $\beta h$ and support budget $\eta h\,2^{\lambda/8}$, then $c h\lambda\le S$. Both errors are measured on the whole $Jn\times Jn$ matrix, including the entries outside the diagonal blocks.

## Depends on

- [Binary linear circuits and gate complexity](binary-linear-circuits-and-gate-complexity.md)
- [Fourier blocks and batch matrices](fourier-blocks-and-batch-matrices.md)
- [Joint error border with rank and support budgets](joint-error-border-with-rank-and-support-budgets.md)

## Proof depends on

- [Some circuit with the least gate count realizes the matrix](gate-complexity-is-attained.md)
- [Circuits give feedback transfers with as many states as gates](circuits-give-feedback-transfers.md)
- [Feedback transfers lie in the geometric border](feedback-transfers-lie-in-the-geometric-border.md)
- [The geometric border lies in the joint error border](geometric-border-lies-in-the-joint-error-border.md)
- [The joint error border grows with its budgets](joint-error-border-grows-with-its-budgets.md)
- [Gate upper bound for batched Fourier transforms](gate-upper-bound-for-batched-fourier-transforms.md)
- [Joint border lower bound for Fourier batches of bounded order](joint-border-lower-bound-for-batches-of-bounded-order.md)
- [Joint border lower bound for Fourier batches of large order](joint-border-lower-bound-for-batches-of-large-order.md)

## Proof outline

Single-transform estimates do not by themselves give a direct-sum lower bound in this model: gates and errors may mix blocks, so the lower bound for one transform does not give the batched one directly. Choose $N\ge2$ with $\sqrt{\log_2 n}\ge1000$ for every $n\ge N$. For $n\ge N$ the large-order bound gives the robust lower bound with constants $c_1=\beta_1/128$, $\beta_1=2^{-100}/400$ and $\eta_1=1/4$, and for $2\le n\le N$ the bounded-order bound gives constants $c_2,\beta_2,\eta_2$. Take $c$, $\beta$ and $\eta$ to be the minima of the two choices: membership in the joint error border with budgets $\beta h$ and $\eta h\,2^{\lambda/8}$ implies membership with the larger budgets of either choice, so the robust lower bound holds for every $n\ge2$, before $\varepsilon$ is chosen. For the exact lower bound, some circuit with $s(T)$ gates realizes $T$, so $T$ is a feedback transfer with at most $s(T)$ states, hence in the geometric border with at most $s(T)$ states, hence in the joint error border with at most $s(T)$ states and any nonnegative budgets, and the robust bound gives $ch\lambda\le s(T)$. The upper bound is the batched gate upper bound.

## Sources

- OpenAI, complete Lean proof [`batchedFourierComplexity`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/BatchedTheorem.lean#L91-L101), through [`batchedFourierComplexity_of_robustLower` and `batchedFourierComplexity_of_largeOrders`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/BatchedTheorem.lean#L50-L82), of its [pinned statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.lean#L294-L311), which is this statement with [these definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.lean#L64-L290). The repository's [formalization catalogue](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml#L1331-L1333) and [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.json) check it against the pinned statement with only the axioms `propext`, `Quot.sound` and `Classical.choice`.
