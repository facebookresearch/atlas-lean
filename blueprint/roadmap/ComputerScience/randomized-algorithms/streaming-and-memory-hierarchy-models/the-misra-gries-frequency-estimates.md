# The Misra–Gries frequency estimates

Let $s$ be a stream of length $m$ over items with decidable equality, let $k \ge 1$ be an integer, and let $f_x$ be the number of occurrences of an item $x$ in $s$. The [Misra–Gries run](misra-gries-heavy-hitters/run.md) with parameter $k$ processes $s$ with [one step](misra-gries-heavy-hitters/step.md) per item, keeping a summary of at most $k - 1$ items with positive counters: an item increments its counter when it is stored or a slot is free (a new item enters with counter $1$); otherwise every stored counter is decremented and the counters that reach $0$ are dropped. Let $\hat f_x$ be the [counter](misra-gries-heavy-hitters/counter.md) of $x$ in the final summary, $0$ when $x$ is not stored.

**Theorem.** $f_x - \lfloor m/k \rfloor \le \hat f_x \le f_x$, with subtraction truncated at $0$. As $\hat f_x$ is an integer, the lower bound is $f_x - m/k \le \hat f_x$ for the real quotient $m/k$.

## Sources

- A. Chakrabarti, *Data Stream Algorithms*, lecture notes, Dartmouth College (update of 1 July 2025), <https://www.cs.dartmouth.edu/~ac/Teach/data-streams-lecnotes.pdf>, Unit 1: Algorithm 1 (Misra–Gries with at most $k - 1$ counters), Algorithm 2 (the thought experiment used in the analysis), Theorem 1.3.1 (one pass, $O(k(\log m + \log n))$ bits, $f_j - m/k \le \hat f_j \le f_j$), and Section 1.4 (finding the frequent items with a second pass).
