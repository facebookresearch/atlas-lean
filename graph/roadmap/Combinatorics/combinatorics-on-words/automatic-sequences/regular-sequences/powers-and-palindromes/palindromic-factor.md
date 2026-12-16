# Palindromic factors of a sequence

For a sequence $a=(a(n))_{n\ge0}$, a *palindrome* is a nonempty contiguous block that reads the same in both directions. The block starting at $i\ge0$ with length $\ell\ge1$ is a palindrome precisely when

$$
a(i+t)=a(i+\ell-1-t)\qquad(0\le t<\ell).
$$

It is *nontrivial* when $\ell\ge2$. This excludes single terms, but includes a pair of equal neighbors.

## Depends on

- [Nonempty factors of an infinite word](../../../morphic-sturmian-words/factor-complexity-of-infinite-words/is-nonempty-factor.md)

## Proof depends on

## Sources

- Daniel Krenn and Jeffrey Shallit, [*Decidability and $k$-regular sequences*](https://doi.org/10.1016/j.tcs.2022.01.018), *Theoretical Computer Science* 907 (2022), 34–44; [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §5, definition before Theorem M.
