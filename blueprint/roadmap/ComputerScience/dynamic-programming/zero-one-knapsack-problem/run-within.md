# A run of `solveCore` within a bound

Memory is a fixed set of separately indexed arrays:
the weight, profit and value arrays, the table (an array of $n + 1$ rows, each an array of
$P + 1$ cells), the witness vector and the output list. `RunWithin ws ps vs W B` says that every
index into these arrays and every value that the run of `solveCore` on the arrays `ws`, `ps`,
`vs` (with $n$ = `ws.size`) and capacity $W$ stores, reads, compares or computes is at most $B$:
* $n + 1$, which bounds every item index and row index, and $(n + 1)(P + 1)$, which bounds every
  column index and the number of cells, where $P$ is the profit sum the run computes; the
  capacity;
* every partial profit sum of `sumArr`, and every weight, profit and value read at an index
  below $n$;
* the table has $n + 1$ rows of $P + 1$ cells each, and every cell holding a weight $w$ at row
  $j$ satisfies $w + w_j \le B$ for $j < n$ (the candidate that `relaxCell` forms from it) and
  $w \le B$ for $j = n$;
* every intermediate result of the scan of the last row is at most $P$;
* at every row $j \le n$, the state of the reconstruction has profit index at most $P$, running
  value at most $B$ and a witness vector of length $n$; and the final value is at most $B$.
No flat address space is assumed: an address is an array together with an index into it.
