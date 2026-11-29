# Reservoir sampling

Let $k \ge 0$ and let a stream arrive one item at a time, at positions $0, 1, 2, \dots$. *Reservoir sampling* keeps a reservoir $R$ of stream positions, initially empty. When the item at position $m$ arrives:
- if $m < k$, position $m$ is added to $R$;
- if $m \ge k$, an index $j$ is drawn uniformly from $\{0, \dots, m\}$, independently of the earlier draws, and if $j \in R$, position $j$ is replaced by $m$; otherwise $R$ is unchanged.

**Theorem.** For every $m \ge k$, after $m$ items $R$ is a uniformly random $k$-element subset of the positions $\{0, \dots, m - 1\}$.

**Proof.** By induction on $m \ge k$. After $k$ items, $R = \{0, \dots, k - 1\}$. Suppose that after $m \ge k$ items $R$ is uniform over the $k$-subsets of $\{0, \dots, m - 1\}$, and the item at position $m$ arrives. Let $T$ be a $k$-subset of $\{0, \dots, m\}$. If $m \notin T$, the new reservoir is $T$ exactly when $R = T$ and $j \notin T$. If $m \in T$, it is $T$ exactly when $j \notin T$ and $R = (T \setminus \{m\}) \cup \{j\}$. In both cases $T$ arises from the $m + 1 - k$ draws $j \in \{0, \dots, m\} \setminus T$, each with one reservoir $R$, and each such pair has probability $\binom{m}{k}^{-1}(m+1)^{-1}$. So $T$ has probability $\tfrac{m+1-k}{m+1}\binom{m}{k}^{-1} = \binom{m+1}{k}^{-1}$.

## Remarks

The update never uses the length of the stream, which need not be known in advance.

## Background

- [The Morris approximate counter](the-morris-approximate-counter.md)

## Sources

- A. Chakrabarti, *Data Stream Algorithms*, lecture notes, Dartmouth College (update of 1 July 2025), <https://www.cs.dartmouth.edu/~ac/Teach/data-streams-lecnotes.pdf>, Section 6.2, Algorithm 10: choosing a uniformly random stream position in one pass by replacing the kept position with the $m$-th one with probability $1/m$, called reservoir sampling there. The source keeps a single position, the case $k = 1$.
