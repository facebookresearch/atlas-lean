# Amortized update and query cost of a dynamic cell-probe structure

A dynamic cell-probe structure, in the [cell-probe model](../range-query-structures/advanced-data-structures/the-cell-probe-model.md), solves a dynamic problem given for each size $n$ by an initial logical state, an update map and an answer map. For each $n$ it consists of a distribution of initial [memories](../range-query-structures/advanced-data-structures/memory.md) with $s(n) \le 2^{w(n)}$ cells of $w(n)$ bits, and of a distribution of [probe programs](../range-query-structures/advanced-data-structures/program.md) (finite deterministic decision trees) for each update and each query; each operation samples its program independently before running, which models fresh private randomness, and only cell contents persist between operations, including writes made by queries. Initialization is not charged.

The structure has *amortized update cost* $t_u$ and *amortized query cost* $t_q$ if, for every $n$ and every fixed finite interleaved sequence of $m_u$ updates and $m_q$ queries, starting from the initial memory distribution, the expected total number of cell probes is at most $m_u t_u(n) + m_q t_q(n)$. Every read and write is charged, repeated accesses included, and all other computation is free. Queries must be correct:

- *Las Vegas*: for every $n$, every sequence of operations and every query after it, every possible execution returns the correct answer for the logical state reached;
- *Monte Carlo*: there are constants $c > 0$ and $n_0 \ge 2$ such that for every $n \ge n_0$, every fixed sequence and every query after it, the correct answer is returned with probability at least $1 - n^{-c}$, over the initialization and all operations' choices.

A deterministic structure is the case of point-mass distributions, where the expected total is the actual total.

## Sources

- Mihai Pătraşcu, Erik D. Demaine, "Logarithmic Lower Bounds in the Cell-Probe Model", SIAM Journal on Computing 35(4) (2006), arXiv:cs/0502041.
- Andrew C. Yao, "Should Tables Be Sorted?", Journal of the ACM 28(3) (1981). The address bound $s(n) \le 2^{w(n)}$, the independent sampling of each operation's program, finite decision trees and fixed operation sequences are conventions adopted here.
