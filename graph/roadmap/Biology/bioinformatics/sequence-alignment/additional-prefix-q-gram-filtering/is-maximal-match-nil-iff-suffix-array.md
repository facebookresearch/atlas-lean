# Maximal exact matches from the suffix array of the reference

Let $R$ and $Q$ be lists
over a linearly ordered alphabet, $Q$ of length $m$, let $L \ge 1$ and $j$ be natural numbers, and
let $P$ be the prefix of length $L$ of the suffix of $Q$ at $j$ (that whole suffix if it is
shorter). Let $[sp, ep)$ be the interval of rows of the suffix array of $R$ that suffix-array
search returns for $P$ (`saSearch`), the rows whose suffix starts with $P$, and write $SA[r]$
for the entry of row $r$. Then a triple $(i, j, \lambda)$ is a maximal exact match of $R$ and $Q$
of length at least $L$ (`IsMaximalMatch` with no uniqueness condition) if and only if
$j + L \le m$ and there is a row $r$ with $sp \le r < ep$ such that $SA[r] = i$, $\lambda$ is the
length of the longest common prefix of the suffix of $R$ at $i$ and the suffix of $Q$ at $j$, and
$i = 0$, or $j = 0$, or $R[i - 1] \ne Q[j - 1]$.

So the maximal exact matches at query position $j$ are given by the rows of one suffix-array
interval whose match is maximal to the left, each with a longest-common-prefix length.
