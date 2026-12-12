# Correctness of one row

If the table `T` of later rows holds the true values `W(i', j)`
at the entries row `i` reads, then after `c` columns the candidate list is the list of the
columns `j ∈ [i, i + c)` with `V(i, j) < splitMin V i j` (the candidates with `V(i, j) < ⊤`,
`lt_splitMin_iff`), in increasing order, and every scanned entry is `W(i, j)`.
