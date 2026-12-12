# At most $m$ maximal unique matches

Let $R$ and $Q$ be lists over a type with decidable
equality, $Q$ of length $m$, let $L$ be a natural number and $U$ a list of lists that contains
$R$. The set of triples $(i, j, \lambda)$ that are maximal exact matches of $R$ and $Q$ of length
at least $L$ whose strings occur exactly once in each list of $U$ (`IsMaximalMatch`) is finite
with at most $m$ elements.

This covers the maximal unique matches ($U = [R]$) and the stricter matches unique in both the
reference and the query ($U = [R, Q]$).
