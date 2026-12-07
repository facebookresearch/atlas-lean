# Consensus number of m-register atomic assignment

For every integer $m \ge 2$, the $m$-register atomic assignment primitive—which atomically writes values to $m$ distinct registers in a single step—has exact consensus number $2m - 2$, witnessing infinitely many distinct finite levels in Herlihy's wait-free consensus hierarchy.

For an integer $m \ge 1$, the *$m$-register assignment* object provides a single-register atomic `read(r)` operation together with an atomic `assign(r_1, v_1; ...; r_m, v_m)` operation that simultaneously writes $v_j$ to register $r_j$ for $m$ distinct register addresses $r_1, \dots, r_m$ in one atomic step.

**Theorem (Herlihy, Section 3.6, Theorems 12 and 13).** For every integer $m \ge 2$, the [consensus number](../part-01/consensus-number.md) of $m$-register assignment is exactly

$$
\mathrm{CN}(m\text{-register assignment}) = 2m - 2.
$$

(For $m = 1$, $1$-register assignment is ordinary atomic read/write registers, whose [consensus number is $1$](../part-01/registers-have-consensus-number-one.md).) Consequently, for every $m \ge 2$, there is no wait-free implementation of $(m + 1)$-register assignment from $m$-register assignment and atomic registers among $2m - 1$ or more processes, and Herlihy's wait-free consensus hierarchy contains infinitely many strictly separated finite levels.

## Proof sketch

- **Lower bound ($\mathrm{CN} \ge 2m - 2$, Theorem 12).** Partition the $2m - 2$ processes into two disjoint groups of size $m - 1$. In phase 1, each group independently solves $(m - 1)$-process consensus using Herlihy's Theorem 11 protocol (where each process assigns its input atomically to its single-writer register and its $m - 2$ pairwise registers within the group, then determines the earliest writer). In phase 2, each process atomically assigns its group's consensus value to $m$ registers: its phase-2 single-writer register plus the $m - 1$ cross-group pairwise registers shared with all processes in the opposite group. Using the pairwise ordering test across opposite-group pairs, each process builds the directed precedence graph between the two groups, finds a source node (having at least one outgoing edge and no incoming edges), and returns that source's group value; all sources belong to the group of the earliest phase-2 assignment.
- **Upper bound ($\mathrm{CN} \le 2m - 2$, Theorem 13).** Suppose for contradiction that $m$-register assignment solves wait-free consensus for $2m - 1$ processes. By a [bivalent valency argument](../part-02/valency-arguments-for-consensus.md), reach a critical bivalent configuration $s$ where every process's next step is a decision step (forcing its default value $0$ or $1$). Every process must have a single-writer register that no other process writes in its poised step (otherwise running all other processes overwrites all of its registers, making a solo execution indistinguishable from its halting), and every pair of processes with opposite defaults must share a register written only by those two processes (otherwise running them in either order followed by all other processes leaves identical register states). Hence any process disagreeing with $k$ other processes must write to at least $k + 1$ distinct registers. Among $2m - 1$ processes whose defaults are not all equal, the smaller default group has size at most $m - 1$, so any process in that group disagrees with at least $m$ others and must atomically assign to at least $m + 1$ registers—contradicting $m$-register assignment.

## Depends on

- [Consensus number](../part-01/consensus-number.md)
- [Separation in the wait-free hierarchy](../part-02/separation-in-the-wait-free-hierarchy.md)
- [Registers have consensus number one](../part-01/registers-have-consensus-number-one.md)

## Proof depends on

- [Valency arguments for consensus](../part-02/valency-arguments-for-consensus.md)
- [Separation in the wait-free hierarchy](../part-02/separation-in-the-wait-free-hierarchy.md)
- [Registers have consensus number one](../part-01/registers-have-consensus-number-one.md)

## Sources

- M. Herlihy, "Wait-Free Synchronization", *ACM Transactions on Programming Languages and Systems* 13(1):124–149, 1991, [doi:10.1145/114005.102808](https://doi.org/10.1145/114005.102808), Section 3.6, Theorems 11, 12, and 13.
