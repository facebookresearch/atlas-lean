# Distinct maximal unique matches start at distinct query positions

Let $R$ and $Q$ be
lists over a type with decidable equality, $L$ a natural number and $U$ a list of lists that
contains $R$. If $(i, j, \lambda)$ and $(i', j, \lambda')$ are maximal exact matches of $R$ and $Q$
of length at least $L$ whose strings occur exactly once in each list of $U$ (`IsMaximalMatch`),
then $i = i'$ and $\lambda = \lambda'$.

This covers the maximal unique matches ($U = [R]$) and the stricter matches unique in both the
reference and the query ($U = [R, Q]$).
