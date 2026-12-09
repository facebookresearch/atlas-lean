# Quantities of an instance below the word bound

For items with profits $p_k$, the
following are at most `wordBound`: $n + 1$, $P + 1$ and $(n + 1)(P + 1)$; the capacity; every
weight $w_k$, value $v_k$ and profit $p_k$ of an item; for $k \le n$, every reachable entry
$A(k, q)$ of the recurrence plus $w_k$ (for $k < n$); and the total value of every selection.
This is a statement about the instance and the recurrence; `solveCore_run_bounds` states the
bounds for the values of a run of `solveCore`.
