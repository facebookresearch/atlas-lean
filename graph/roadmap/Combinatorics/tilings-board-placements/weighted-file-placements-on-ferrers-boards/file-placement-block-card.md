# Size of the block $P(F_0)$

Let $m \ge 2$, let $B$ be a singleton board for $m$, and number its rows from $0$, with row $r$
in level $\lfloor r/m \rfloor$. Let $F_0$ be a file placement on $B$. Among the levels holding at
least two cells of $F_0$, let $l$ be one holding the fewest (the lowest on ties), and let $c_0$ be
the leftmost cell of $F_0$ in level $l$.

The block $P(F_0)$ consists of all file placements $F$ on $B$ that have exactly the same cells
as $F_0$ outside level $l$, use exactly the same columns as $F_0$ within level $l$, and contain
$c_0$. If level $l$ contains $n$ cells of $F_0$, then $|P(F_0)| = m^{n-1}$.

## Sources

- Kenny Barrese, *Weighted File Placements on Singleton Boards*, INTEGERS 24 (2024), Article A58, Lemma 7.
