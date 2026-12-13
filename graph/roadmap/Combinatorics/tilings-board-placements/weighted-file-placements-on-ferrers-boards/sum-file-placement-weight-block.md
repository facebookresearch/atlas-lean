# Cancellation of the weights over a block

Let $m \ge 2$ and let $B$ be a singleton board for $m$. Number the rows from $0$; row $r$ is in
level $\lfloor r/m \rfloor$. Let $F_0$ be a file placement on $B$. Among the levels holding at
least two cells of $F_0$, let $l$ be one holding the fewest (the lowest on ties), and let $c_0$ be
the leftmost cell of $F_0$ in level $l$.

The block $P(F_0)$ consists of all file placements $F$ on $B$ that have exactly the same cells
as $F_0$ outside level $l$, use exactly the same columns as $F_0$ within level $l$, and contain
$c_0$. For a placement $F$, let $f_r$ be its number of cells in row $r$. Its $m$-weight is the
product of the $m$-falling factorials of $1$ with $f_r$ factors, one for each occupied row:

$$
\mathrm{wt}_m(F) = \prod_{r:\, f_r > 0} \prod_{j=0}^{f_r-1} (1 - mj).
$$

The $m$-weights over the block sum to $0$: $\sum_{F \in P(F_0)} \mathrm{wt}_m(F) = 0$.

## Sources

- Kenny Barrese, *Weighted File Placements on Singleton Boards*, INTEGERS 24 (2024), Article A58, Theorem 9.
