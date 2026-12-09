# Length of an effective construction sequence

An effective construction sequence of radius-one width at most $w$ for a graph on $n$ vertices has at most $(2w+1)n$ operations. Effectiveness matters: a resolve that acts only on already resolved pairs could otherwise be repeated arbitrarily often.

## Proof

Before a merge of parts $A$ and $B$, postpone any preceding resolve in the current block of resolves that touches neither $A$ nor $B$. It can be performed on the same parts after the merge. This reordering does not increase the radius-one width: omitting resolved pairs before the merge can only reduce reach, and the merge coarsens the partition. Repeat along the sequence. In the block now charged to a merge, there are at most $w$ effective resolves involving $A$ and at most $w$ involving $B$. Indeed, just before the merge a vertex of the part can reach every partner part in the resolved-pair graph, and repeating a resolve on the same two parts would be ineffective. There are at most $n-1$ merges and at most one final effective resolve on the last part. Counting these operations gives the claimed bound.

## Depends on

- [Construction sequences and their width](construction-sequences.md)

## Proof depends on

## Sources

- J. Dreier and S. Toruńczyk, “Merge-Width and First-Order Model Checking,” [STOC 2025](https://doi.org/10.1145/3717823.3718259); [arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1), Section 3.2, Lemma 3.4 and its proof.
