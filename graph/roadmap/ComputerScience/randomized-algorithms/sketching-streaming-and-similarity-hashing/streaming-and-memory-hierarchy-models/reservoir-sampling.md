# Reservoir sampling

Let $k$ be a nonnegative integer. A stream arrives one item at a time, with no advance knowledge of its length. Number positions from zero, so the $i$-th arrival has position $i-1$. *Reservoir sampling* starts with an empty set $R$ of [positions](positions.md) and stores the [item at each retained position](tagged.md).

- The first $k$ arrivals fill $R$.
- At each arrival $i > k$, [draw](draw.md) a position uniformly from $\{0,\ldots,i-1\}$, independently of earlier draws. If it lies in $R$, [replace it](replace-position.md) by $i-1$; otherwise leave $R$ unchanged.

**Theorem.** After any prefix of length $m \ge k$, the set $R$ is uniform over all $k$-element subsets of $\{0,\ldots,m-1\}$. Distinct positions can carry equal items. For $k=1$, one pass yields a single position, uniform among the $m$ positions. For $k=0$, the reservoir stays empty, including when $m=0$.

For another streaming algorithm, see [the Morris approximate counter](the-morris-approximate-counter.md).

## Sources

- A. Chakrabarti, *Data Stream Algorithms*, lecture notes, Dartmouth College (update of 1 July 2025), <https://www.cs.dartmouth.edu/~ac/Teach/data-streams-lecnotes.pdf>, Section 6.2, Algorithm 10: choosing a uniformly random stream position in one pass by replacing the kept position with the $m$-th one with probability $1/m$, called reservoir sampling there. The case of $k > 1$ is proved here.
