# Simple regret of a fixed-budget uniform experiment

Suppose centered rewards are
$1$-sub-Gaussian for every arm, and $n\ge k\ge1$. After $n$ cyclic pulls let $J$ denote the least
empirical maximizer and $\Delta_i=\max_j\mu_j-\mu_i$ the gap in arm means. For every $x\ge0$,

$$\mathbb E\Delta_J\le x+\sum_{i:\Delta_i>x}\Delta_i\exp(-\lfloor n/k\rfloor\Delta_i^2/4).$$

The expectation is under the joint product law of the independent arm stacks, each consisting of
i.i.d. draws from its arm law, and includes any partially completed cycle.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, DOI 10.1017/9781108571401, [authors' online edition](https://tor-lattimore.com/downloads/book/book.pdf), Theorem 33.1 (pp. 403–404) before minimization over the cutoff, here stated in the reward-stack model of §4.6 (p. 65).
