# The Misra–Gries frequency estimates

Let $\sigma = a_1 \cdots a_m$ be a stream of tokens from $[n]$, with frequencies $f_j = |\{i : a_i = j\}|$, and let $k \ge 1$ be an integer. The *Misra–Gries* algorithm keeps an associative array $A$ of at most $k - 1$ counters. On each token $j$:
- if $j$ has a counter, increment it;
- otherwise, if fewer than $k - 1$ counters exist, create $A[j] = 1$;
- otherwise, decrement every counter and delete those that reach $0$.

Afterwards, the estimate for a token $a$ is $\hat f_a = A[a]$ if $a$ has a counter, and $0$ otherwise.

**Theorem.** For any length bound $M$, a single left-to-right pass recovers the entire Misra–Gries table for every such stream of length $m \le M$ using at most

$$
(k-1)\bigl(\lceil\log_2(n+1)\rceil + \lceil\log_2(M+1)\rceil\bigr)
$$

bits of state. This is $O(k(\log m + \log n))$ bits for $M=m$ as $m,n$ grow. The estimates satisfy

$$
f_a - \frac{m}{k} \le \hat f_a \le f_a \qquad \text{for every } a \in [n].
$$

Every token with $f_a > m/k$ retains a counter. A second pass counting just the at most $k-1$ retained keys returns exactly the tokens above this strict threshold.

## Sources

- A. Chakrabarti, *Data Stream Algorithms*, lecture notes, Dartmouth College (update of 1 July 2025), <https://www.cs.dartmouth.edu/~ac/Teach/data-streams-lecnotes.pdf>, Unit 1: Algorithm 1 (Misra–Gries with at most $k - 1$ counters), Algorithm 2 (the thought experiment used in the analysis), Theorem 1.3.1 (one pass, $O(k(\log m + \log n))$ bits, $f_j - m/k \le \hat f_j \le f_j$), and Section 1.4 (finding the frequent items with a second pass) (not read; unverified). The explicit bit bound is derived here.
