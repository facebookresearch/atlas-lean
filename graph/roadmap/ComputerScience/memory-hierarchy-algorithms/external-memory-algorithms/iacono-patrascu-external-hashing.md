# Iacono–Pătraşcu: optimal update–query tradeoff for external-memory dictionaries

Iacono and Pătraşcu gave a hashing-based external-memory dictionary with $O(\lambda/B)$ update time and $O(\log_{\lambda} n)$ query time for every $\max\{\lg\lg n, \log_M n\} \le \lambda \le B$, and a cell-probe lower bound $t_q = \Omega(\lg n / \lg(B t_u))$ for structures whose expected amortized update cost $t_u$ is at most $1 - \varepsilon$ and whose cache is small.

**Theorem (Iacono–Pătraşcu, 2012).** The *dictionary problem* maintains a set of at most $n$ keys from a universe $U$ under insertions, deletions and exact membership queries (keys may carry associated data, which a query retrieves). In the external-memory model, memory is partitioned into pages of $B$ words of $\Omega(\lg |U|)$ bits, accessing a page costs one unit, and the processor has a cache of $M\ge B$ words that is free to access.

- *Upper bound.* For sufficiently large $n$ and every $\lambda\ge2$ with $\max\{\lg\lg n, \log_M n\} \le \lambda \le B$ there is a Las Vegas (always correct, randomized) dictionary such that: for every sequence of operations, with high probability the total cost of the updates is $O(\lambda/B)$ per update, amortized over the sequence; and each query costs $O(\log_{\lambda} n)$ with high probability. Deletions are logged as special insertions and the structure is rebuilt globally after $O(n)$ deletions.
- *Lower bound.* Fix a constant $\varepsilon \gt 0$. Consider any possibly randomized data structure for the membership problem with at most $n$ keys from the universe $[2n] = \{0, \dots, 2n-1\}$, in the cell-probe model with cells of $O(B \lg n)$ bits and a cache (state preserved between operations) of $M$ *bits*, where $B \ge \lg n$ and $M \le n^{1 - \varepsilon}$; let $t_u$ be its expected amortized update time and $t_q$ its query time, a query having to be correct with probability at least $1 - C_\varepsilon$ for a constant $C_\varepsilon$ depending on $\varepsilon$. If $2/B \le t_u \le 1 - \varepsilon$, then $t_q = \Omega(\lg n / \lg(B t_u))$, where $\lg(B t_u) \ge 1$. (The source states the bound for all $t_u \le 1 - \varepsilon$; the restriction $t_u \ge 2/B$ only keeps the logarithm at least $1$.)

The two results are compared as follows. Take the universe $[2n]$, so that a word has $\Theta(\lg n)$ bits, a page of $B$ words is a cell of $\Theta(B \lg n)$ bits, and a cache of $M$ words holds at most $C_0 M \lg n$ bits for the constant $C_0$ of the word size; assume $B \ge \lg n$ and $C_0 M \lg n \le n^{1 - \varepsilon}$, so that the lower bound's hypotheses on cell size and cache hold in actual bits. The lower bound concerns the *actual* expected amortized update cost $t_u$: any structure whose expected amortized update cost satisfies $2/B \le t_u \le 1 - \varepsilon$ has $t_q = \Omega(\lg n / \lg(B t_u))$; for $t_u<2/B$, pad updates to expected cost $2/B$ before comparing. In particular, for $\lambda\ge2$, if $t_u \le K\lambda/B$ for a constant $K$ and $t_u \le 1 - \varepsilon$, then $t_q = \Omega(\log_{\lambda} n)$, constants depending on $\varepsilon$ and $K$. The upper bound gives update cost $O(\lambda/B)$ only as an asymptotic bound holding with high probability, so it does not by itself place that structure under the lower theorem's absolute cap $t_u \le 1 - \varepsilon$: an upper guarantee $O(\lambda/B)$ with constant $2$ is compatible with $t_u \gt 1 - \varepsilon$ at $\lambda = (1 - \varepsilon) B$, and a high-probability bound is an expectation bound only with a worst-case cap or a fallback analysis, which is not stated here. The matching is therefore the following: for $\max\{\lg\lg n, \log_M n, 2\} \le \lambda \le B$, the upper bound achieves query cost $O(\log_{\lambda} n)$ with update cost $O(\lambda/B)$ with high probability, and no structure with expected amortized update cost at most $\min\{K\lambda/B, 1 - \varepsilon\}$ answers queries in $o(\log_{\lambda} n)$. No claim of optimality is made beyond this, in particular not for the upper structure itself near $\lambda = B$, nor for caches above $n^{1 - \varepsilon}$ bits, where the lower bound does not apply.

## Expansion

The upper bound shrinks keys to $O(\lg n)$ bits by hashing and organizes them in a recursive hierarchy of gadgets: each level buffers incoming keys as in a buffer tree and distributes them in bulk by a distribution hash, while each gadget keeps enough hash information (page and shadow hashes) that a query probes $O(1)$ pages per level; the fan-out $\lambda$ between levels gives $\log_{\lambda} n$ levels, and the amortized cost of moving a key down is $O(\lambda/B)$. The lower bound groups the updates before a random query into epochs of $\lambda^i$ updates, looking back in time; since an epoch's updates write few cells on average (Observation: $\mathbb{E}|W_i| \le \lambda^i t_u$) and the cache holds at most $M \lt n^{1-\varepsilon}$ bits, a communication argument shows that a query must probe cells written in a constant fraction of the $\Omega(\varepsilon \log_{\lambda} n)$ epochs whose size exceeds $M$.

Key unstated prerequisites needed before this node is ready for formalization:

- The external-memory model, and its cell-probe counterpart with cells of $O(B \lg n)$ bits and an $M$-bit cache.
- Buffer trees and hash-based key shrinkage, and the recursive gadget construction with its amortized analysis.
- Global rebuilding for deletions.
- Epoch (chronogram-style) arguments with an encoding or communication bound for membership.

## Depends on

- [The external-memory model](the-external-memory-model.md)

## Proof depends on

- [The external-memory model](the-external-memory-model.md)
- [Arge: the buffer tree](arge-buffer-tree.md)

## Sources

- J. Iacono and M. Pătraşcu, “Using Hashing to Solve the Dictionary Problem (In External Memory)”, *Proceedings of the Twenty-Third Annual ACM-SIAM Symposium on Discrete Algorithms* (2012), 570–582, [doi:10.1137/1.9781611973099.48](https://doi.org/10.1137/1.9781611973099.48) (Theorem 2 for the upper bound, Theorem 3 for the lower bound, and Section 2.1 for deletions, in the author version [https://arxiv.org/abs/1104.2799](https://arxiv.org/abs/1104.2799)).
