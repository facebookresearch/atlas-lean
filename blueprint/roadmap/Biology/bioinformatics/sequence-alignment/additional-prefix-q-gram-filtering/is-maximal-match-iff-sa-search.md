# Uniqueness of a maximal match read off suffix-array intervals

Let $R$ and $Q$ be lists
over a linearly ordered alphabet, $L$ a natural number and $U$ a list of lists. A triple
$(i, j, \lambda)$ is a maximal exact match of $R$ and $Q$ of length at least $L$ whose string
occurs exactly once in each list of $U$ (`IsMaximalMatch`) if and only if it is a maximal exact
match of length at least $L$ with no uniqueness condition and, for every list $T$ of $U$, the
interval $[sp, ep)$ of rows of the suffix array of $T$ that suffix-array search returns for the
string $R[i, i + \lambda)$ (`saSearch`) has width $ep - sp = 1$.

In particular a maximal unique match ($U = [R]$) is a maximal exact match whose string has a
suffix-array interval of width one in $R$.
