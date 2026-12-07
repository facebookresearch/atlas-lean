# A search scheme for two errors over three parts

Write a search as (order, lower bounds,
upper bounds) with the parts numbered $1, 2, 3$. The three searches
$\mathcal{S}_1 = (123, 000, 022)$, $\mathcal{S}_2 = (321, 000, 012)$ and
$\mathcal{S}_3 = (213, 001, 012)$ form a search scheme for $k = 2$ errors over $p = 3$ parts:
each order has the connectivity property, the bounds of each search satisfy $L \le U$ and are
non-decreasing, and every distribution of at most two errors over the three parts is accepted by
one of the three searches. $\mathcal{S}_1$ matches $P_1$ exactly and extends to the right with up
to two errors; $\mathcal{S}_2$ matches $P_3$ exactly, then allows one error in $P_2$ and two in
total; $\mathcal{S}_3$ matches $P_2$ exactly, extends to the left with at most one error, then to
the right with between one and two errors in total.

## Sources

- L. Renders, K. Marchal, J. Fostier, "Dynamic partitioning of search patterns for approximate pattern matching using search schemes", iScience 24(7) (2021) 102687, Introduction.
