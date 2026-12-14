# Conditional branch-size probabilities at a coalescent level

Let $\Lambda$ be a nonzero finite measure on $[0,1]$. Let $n\ge2$ be an integer; a leaf is one sampled DNA sequence. Let $(\Pi_t)_{t\ge0}$ be the $\Lambda$-coalescent on partitions of $\{1,\ldots,n\}$, the continuous-time Markov chain with the [Λ-coalescent rate matrix](../../coalescents/the-coalescent-rate-matrix-on-partitions-of-a-fi.md) $Q^\Lambda_n$, started from the partition of $\{1,\ldots,n\}$ into singletons. Let $Y_t$ be its number of blocks, its [block-counting process](../../coalescents/block-counting-generator.md), and let $\mathbb P_n$ denote this law, so $Y_0=n$.

For an integer $k$ with $2\le k\le n$, let

$$
H_k=\{\text{there is a time }t\ge0\text{ with }Y_t=k\}.
$$

On $H_k$, let $\Pi^{(k)}$ be the partition during the time interval on which $Y_t=k$; it is constant there, since blocks only merge. Choose one of its $k$ blocks uniformly at random, independently of the coalescent. When $\mathbb P_n(H_k)>0$, and for an integer $b$ with $1\le b\le n-(k-1)$, define $p^{(n)}[k,b]$ to be the conditional probability, given $H_k$, that the chosen block has exactly $b$ elements, that is, that the chosen branch subtends exactly $b$ of the $n$ leaves.

The source specifies “a given one of these $k$ branches (e.g.\ the first, if we think of some ordering)” and that it “subtends exactly $b$ leaves” (arXiv:1305.6043, definition of $p^{(n)}[k,b]$ immediately before the expected-spectrum proposition, label prop:Exi).

This definition includes $k=n$ and does not assign a conditional probability when $\mathbb P_n(H_k)=0$.

## Depends on

- [The Λ-coalescent rate matrix on partitions of a finite sample](../../coalescents/the-coalescent-rate-matrix-on-partitions-of-a-fi.md)
- [Generator of the Λ-coalescent block-counting process](../../coalescents/block-counting-generator.md)

## Sources

- M. Birkner, J. Blath and B. Eldon, Statistical properties of the site-frequency spectrum associated with Λ-coalescents, Genetics 195 (2013), 1037–1053. <https://doi.org/10.1534/genetics.113.156612> Locator: the definition of $p^{(n)}[k,b]$ preceding the expected-spectrum proposition; arXiv:1305.6043, immediately before the proposition labeled prop:Exi.
