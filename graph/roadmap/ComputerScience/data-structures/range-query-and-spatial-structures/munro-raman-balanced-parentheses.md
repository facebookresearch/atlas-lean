# Munro–Raman: succinct balanced parentheses and static trees

Munro and Raman represented a balanced parenthesis sequence of length $2n$ in $2n + o(n)$ bits with constant-time matching and enclosing queries, yielding ordinal trees on $n$ nodes in $2n + o(n)$ bits with constant-time navigation.

**Theorem (Munro–Raman, 2001).** Let $n \ge 1$ and let $P = P[1..2n]$ be a balanced sequence of $n$ open and $n$ close parentheses. On a word RAM with $\Theta(\log n)$-bit words, $P$ can be stored in $2n + o(n)$ bits so that the following operations take $O(1)$ time:

- $\mathrm{Excess}(i)$ for $1 \le i \le 2n$: the number of open minus the number of close parentheses in $P[1..i]$;
- $\mathrm{FindClose}(i)$ for an open parenthesis $P[i]$: the position of its matching close parenthesis, and $\mathrm{FindOpen}(j)$ for a close parenthesis $P[j]$: the position of its matching open parenthesis;
- $\mathrm{Enclose}(i)$ for an open parenthesis $P[i]$: the position of the open parenthesis of the closest pair strictly enclosing the pair opened at $i$, or a null answer if that pair is outermost (not enclosed by any pair).

Consequently, an ordinal (rooted, ordered) tree on $n$ nodes, encoded by the depth-first sequence that writes an open parenthesis on entering and a close parenthesis on leaving each node, is represented in $2n + o(n)$ bits with $O(1)$-time $\mathrm{parent}$ (null at the root), $\mathrm{firstchild}$ (null at a leaf), $\mathrm{nextsibling}$ (null at a last child) and $\mathrm{subtreesize}$, close to the information-theoretic minimum $\log_2 C_{n-1} = 2n - O(\log n)$ bits, where $C_{n-1} = \frac{1}{n}\binom{2n-2}{n-1}$ is the number of ordinal trees on $n$ nodes.

## Expansion

Split $P$ into blocks of $b = \Theta(\log n)$ consecutive positions. A parenthesis is *far* if its match lies in a different block. Following Jacobson, a far parenthesis is a *pioneer* if the block of its match differs from the block of the match of the previous far parenthesis of the same kind in its block (the first far parenthesis of each kind in a block is a pioneer). Not every far parenthesis is a pioneer: in the sequence of $n$ opens followed by $n$ closes almost all pairs are far, but consecutive far opens of a block match into the same block except at $O(1)$ changes per block. The pioneers are few because the pairs (block of a pioneer, block of its match) are pairwise distinct for each block and form an outerplanar graph on the $2n/b$ blocks, which has $O(n/b)$ edges; so there are $O(n/\log n)$ pioneers. Explicit pointers for them would not fit: each needs $\Theta(\log n)$ bits, and there can be $\Theta(n/\log n)$ pioneers, for $\Theta(n)$ bits. Instead the set of positions of pioneers and their matching partners, a subset of $[1, 2n]$ with $O(n/\log n)$ elements, is stored in $O(n \log \log n/\log n) = o(n)$ bits with constant-time rank and select, and the subsequence $P'$ of pioneers and their matches, itself balanced and of length $O(n/\log n)$, is stored explicitly and processed by the same scheme once more. Its own pioneers number $O(n/\log^2 n)$, and for those explicit $\Theta(\log n)$-bit pointers cost only $O(n/\log n)$ bits. To find the match of a far open parenthesis at position $i$, take the nearest open pioneer $p$ at or before $i$ in its block (it exists, since the first far open parenthesis of a block is a pioneer; found by rank and select), map $p$ to $P'$ by rank, find its match in $P'$ (by a table lookup, or by the stored pointer at the second level), and map back by select; the match of $i$ lies in the same block as the match of $p$, and it is the first position there whose excess equals $\mathrm{Excess}(i) - 1$, found by a table lookup. All tables are indexed by bit strings of length $\frac12 \log n$ and use $O(\sqrt n \log^2 n)$ bits; matches inside a block use the same tables. $\mathrm{Enclose}$ is reduced to a matching query on pioneers similarly, and the tree operations are expressed through $\mathrm{FindClose}$, $\mathrm{Enclose}$ and rank and select on $P$.

Key unstated prerequisites needed before this node is ready for formalization:

- Succinct rank and select on bit vectors.
- Balanced parenthesis sequences and their correspondence with ordinal trees.
- Far parentheses, pioneers and the outerplanarity argument bounding their number by $O(n/\log n)$, and table lookup for small blocks.

## Depends on

- [Rooted ordered tree](../disjoint-sets-and-dynamic-trees/euler-tour-tree/tree.md)

## Proof depends on

- [Succinct rank and select](advanced-data-structures/succinct-rank-and-select.md)
- [Rooted ordered tree](../disjoint-sets-and-dynamic-trees/euler-tour-tree/tree.md)

## Sources

- J. I. Munro and V. Raman, “Succinct Representation of Balanced Parentheses and Static Trees”, *SIAM Journal on Computing* 31(3) (2001), 762–776, [doi:10.1137/s0097539799364092](https://doi.org/10.1137/s0097539799364092) (main theorems, stated in Section 1).
