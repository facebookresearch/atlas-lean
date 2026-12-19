# The Count-Min sketch

Let $\varepsilon > 0$ and $0 < \delta < 1$. A stream over a finite set $X$ of keys consists of updates $(j, c)$ with $j \in X$ and a natural number $c$ (possibly $0$), the *cash-register* model, and the frequency $f_j$ is the [total weight](weighted-freq.md) of the updates to $j$. Write $\|f_{-a}\|_1 = \sum_{j \ne a} f_j$.

The *Count-Min sketch* keeps a $t \times k$ array $C$ of [counters](../../data-structures/hashing/count-min-sketch-deterministic-guarantees/counter.md), with $k = \lceil 2/\varepsilon \rceil$ and $t = \lceil \log_2(1/\delta) \rceil$, and $t$ hash functions $h_1, \dots, h_t : X \to [k]$, one per row, given by seeds drawn uniformly and independently from a finite family with the [collision condition](../../data-structures/hashing/universal-hashing/is-universal-on.md): for any two distinct keys, at most a $1/k$ fraction of the seeds make them collide (as in a 2-universal family).
- Each update $(j, c)$ adds $c$ to $C[i][h_i(j)]$ for every row $i$.
- The [estimate](seeded-estimate.md) for $a$ is $\hat f_a = \min_i C[i][h_i(a)]$.

**Theorem.** For a fixed stream and every fixed $a$:
1. $\hat f_a \ge f_a$ for every choice of the seeds;
2. $\Pr\bigl[\hat f_a > f_a + \varepsilon \|f_{-a}\|_1\bigr] \le \delta$.

**Proof.**
1. Every counter that $a$ hashes to has received all of $a$'s weight, and all weights are nonnegative.
2. The excess $X_i = \sum_{j \ne a} f_j [h_i(j) = h_i(a)]$ in row $i$ is nonnegative, and has expectation at most $\|f_{-a}\|_1/k$ by the collision condition. If $\|f_{-a}\|_1 = 0$, every excess is $0$. Otherwise Markov's inequality gives $\Pr[X_i > \varepsilon\|f_{-a}\|_1] \le 1/(k\varepsilon) \le 1/2$. The rows are independent, so the minimum excess exceeds $\varepsilon\|f_{-a}\|_1$ with probability at most $2^{-t} \le \delta$.

## Background

- [The Misra–Gries frequency estimates](the-misra-gries-frequency-estimates.md)

## Sources

- A. Chakrabarti, *Data Stream Algorithms*, lecture notes, Dartmouth College (update of 1 July 2025), <https://www.cs.dartmouth.edu/~ac/Teach/data-streams-lecnotes.pdf>, Section 5.4: Algorithm 9 (the Count-Min sketch with $k = 2/\varepsilon$ columns, $t = \lceil \log(1/\delta) \rceil$ rows, and independent 2-universal hash functions), and Section 5.4.1 (the overestimate in the cash-register model, $\mathbb{E} X_i = \|f_{-a}\|_1/k$, Markov's inequality, and independence of the rows). The source takes positive update weights and pairwise-independent hash functions; the statement here, with zero weights allowed and only the collision condition on the family, is derived here.
