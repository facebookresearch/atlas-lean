# Joint border lower bound for Fourier batches of bounded order

Use the [Fourier blocks and batch matrices](fourier-blocks-and-batch-matrices.md) and the [joint error border with rank and support budgets](joint-error-border-with-rank-and-support-budgets.md).

**Theorem.** For every natural $N\ge2$ there are reals $c,\beta,\eta>0$ with the following property. Let $J$ and $n$ be naturals with $2\le n\le N$, $K$ a field, $F_1,\dots,F_J$ Fourier blocks of order $n$ over $K$ with batch matrix $T$, and $S$ a natural number, and put $h=Jn$ and $\lambda=\sqrt{\log_2 n}$. If $T$ is in the joint error border with at most $S$ states, rank budget $\beta h$ and support budget $\eta h\,2^{\lambda/8}$, then

$$
c\,h\lambda\le S.
$$

The constants depend only on $N$, not on $J$, $K$, the groups or the directions.

## Depends on

- [Joint error border with rank and support budgets](joint-error-border-with-rank-and-support-budgets.md)
- [Fourier blocks and batch matrices](fourier-blocks-and-batch-matrices.md)

## Proof depends on

- [Two-minor bound for the joint error border of a Fourier batch](two-minor-bound-for-the-joint-error-border-of-a-batch.md)

## Proof outline

Put $L=\sqrt{\log_2 N}$ and $a=2^{L/8}$, and take $c=1/(4NL)$, $\beta=1/(16N)$ and $\eta=1/(16Na)$. Since $n\le N$, both budgets are at most $J/16$ and $ch\lambda\le J/4$. The two-minor bound gives $J\le2(S+J/16+J/16)$, so $ch\lambda\le J/4\le S$.

## Sources

- OpenAI, complete Lean proof [`batchFourier_bounded_orders`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/BatchedBoundedOrders.lean#L15-L55). It is part of the proof of `batchedFourierComplexity`, which the repository's [formalization catalogue](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml#L1331-L1333) and [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.json) check with only the axioms `propext`, `Quot.sound` and `Classical.choice`.
