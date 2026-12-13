# Two-minor bound for the joint error border of a Fourier batch

Use the Fourier blocks, batch matrices and joint error border of [batched Fourier transforms and the joint error border](batched-fourier-transforms-and-the-joint-error-border.md).

**Theorem.** Let $K$ be a field, $n\ge2$ and $J$ naturals, $B_1,\dots,B_J$ Fourier blocks of order $n$ over $K$ with batch matrix $T$, $s$ a natural number and $r,t$ reals. If $T$ is in the joint error border with at most $s$ states, rank budget $r$ and support budget $t$, then

$$
J\le 2\,(s+r+t).
$$

The rank and support errors and the feedback system may mix all blocks.

## Depends on

- [Batched Fourier transforms and the joint error border](batched-fourier-transforms-and-the-joint-error-border.md)

## Proof depends on

None.

## Proof outline

Every entry of a block's matrix is nonzero. In each block take the first row, and either the first or the second column: the two $J\times J$ submatrices of $T$ on these rows and columns are diagonal with nonzero diagonals, so the product of the two minors is a polynomial that does not vanish at $T$. For a sum $A'+B'+Z'$ as in the joint error border, restricted to common rows and to two disjoint column lists, each restricted rank is at most the rank of the input readout part $D$ restricted to those columns plus $s+\operatorname{rank}B'+\operatorname{rank}Z'$, since the state part $C(I-A)^{-1}B$ has rank at most $s$. A row of $D$ has at most one nonzero entry, so the two restricted ranks of $D$ add up to at most $J$, and $\operatorname{rank}Z'$ is at most its number of nonzero entries. If $J>2(s+r+t)$, one of the two minors therefore vanishes at every such sum, so the product vanishes on all of them and, by border membership, at $T$, a contradiction.

## Sources

- OpenAI, complete Lean proofs [`JointErrorBorderAtMost.two_minors` and `batchFourier_two_minors`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/BatchedTwoMinors.lean#L137-L171). They are part of the proof of `batchedFourierComplexity`, which the repository's [formalization catalogue](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml#L1331-L1333) and [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.json) check with only the axioms `propext`, `Quot.sound` and `Classical.choice`.
