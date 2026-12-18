# Loop bound for finite Treiber stack clients

Start with the empty Treiber stack without node reuse. Fix $n \ge 1$ threads.
For each $i$ from $1$ to $n$, give thread $i$ a finite sequence of $m_i$ push
and pop calls with arbitrary allowed arguments. It runs them in order. The
threads run in parallel under an arbitrary schedule.

The total number of iterations of the push and pop loops across all threads
is at most

$$
n \sum_{i=1}^{n} m_i.
$$

Count each attempt, including the last attempt of a call and an iteration
that returns on reading null. A thread with $m_i=0$ has no calls to execute.

## Depends on

- [The Treiber stack without node reuse](treiber-stack-without-node-reuse.md)
- [Atomic words with compare-and-swap](atomic-words-with-compare-and-swap.md)

## Sources

- [J. Hoffmann, M. Marmar and Z. Shao, *Quantitative Reasoning for Proving Lock-Freedom*](https://www.cs.cmu.edu/~janh/papers/lockfree2013.pdf), LICS 2013, Fig. 1 and §III, the bound for $m_i$ operations per thread; §§V–VI and Fig. 5, Treiber row: counting loop iterations and the budget per operation.
