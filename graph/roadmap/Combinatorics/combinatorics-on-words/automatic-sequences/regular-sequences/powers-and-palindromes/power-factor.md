# Integer powers and squares in a sequence

Let $a=(a(n))_{n\ge0}$ be a sequence and let $\alpha\ge2$ be an integer. An *$\alpha$-power* is a contiguous block consisting of $\alpha$ copies of the same nonempty word. More precisely, the block starts at some $i\ge0$, has length $\alpha m$ for an integer $m\ge1$, and satisfies

$$
a(i+sm+t)=a(i+t)\qquad(0\le s<\alpha,\ 0\le t<m).
$$

Thus $m$ is the length of one copy, not the length of the whole block. A *square* is a $2$-power: two adjacent copies.

## Depends on

- [Nonempty factors of an infinite word](../../../morphic-sturmian-words/factor-complexity-of-infinite-words/is-nonempty-factor.md)

## Proof depends on

## Sources

- Daniel Krenn and Jeffrey Shallit, [*Decidability and $k$-regular sequences*](https://doi.org/10.1016/j.tcs.2022.01.018), *Theoretical Computer Science* 907 (2022), 34–44; [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §5, definition before Theorem M.
