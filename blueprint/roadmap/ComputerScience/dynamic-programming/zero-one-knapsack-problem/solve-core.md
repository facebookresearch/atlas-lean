# Profit-indexed knapsack on arrays

Given the arrays of weights, profits and values of $n$
items and a capacity $W$, compute $P = \sum_k p_k$, fill the $(n + 1) \times (P + 1)$ table, take
the largest $p^\ast \le P$ with $A(n, p^\ast) \le W$, reconstruct the witness as an $n$-bit
vector with its true value, and emit the selected indices as a list (`emit`). The proof
`hn : ws.size = items.length` only types the output indices: every loop bound is the stored
$n$ = `ws.size`.
