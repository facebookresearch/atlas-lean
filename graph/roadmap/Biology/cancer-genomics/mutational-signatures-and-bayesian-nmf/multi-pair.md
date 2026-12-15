# Multi Pair

Factor data for row arrays `A` and `B` whose columns are tuples $p$ of matched indices: a
matrix GSVD `row` of $(A,B)$ and, for every mode $i$, a GSVD `col i` of `columnMode A i` and
`columnMode B i`, whose entries are $A[k,p]$ and $B[h,p]$ at $((k,p_{-i}),p_i)$ and
$((h,p_{-i}),p_i)$. It is data, not an existence algorithm.
