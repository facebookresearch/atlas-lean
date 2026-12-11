# Search schemes are lossless

Let $k$ and $p$ be natural numbers and $\mathcal{S}$ a search
scheme for $k$ errors over $p$ parts. Let $T$ be a text over an alphabet with decidable equality
and $P = P_0 P_1 \cdots P_{p-1}$ a pattern split into $p$ consecutive, possibly empty, parts, part
$P_i$ starting at position $s_i = |P_0 \cdots P_{i-1}|$ of $P$.

* Hamming distance: for every position $j$ with $j + |P| \le |T|$ at which $P$ differs from the
  factor $T[j, j + |P|)$ in at most $k$ positions, some search of $\mathcal{S}$ accepts the
  distribution $e$ in which $e_i$ is the number of positions at which $P_i$ differs from the
  factor $T[j + s_i, j + s_i + |P_i|)$ under it.
* Edit distance: if $p \ge 1$, then for all natural numbers $a$ and $b$ such that the factor
  $T[a, b)$, the letters of $T$ at the positions $a \le t < b$, is at edit distance at most $k$
  from $P$, there are pieces $W_0, \dots, W_{p-1}$ with $T[a, b) = W_0 W_1 \cdots W_{p-1}$ such
  that some search of $\mathcal{S}$ accepts the distribution $e_i = d(P_i, W_i)$, $d$ the edit
  distance.

So the errors of every occurrence with at most $k$ errors fall within the bounds of some search
of the scheme: with the parts taken in that search's order, the cumulative number of errors after
each step lies between the search's lower and upper bounds for that step.

## Sources

- L. Renders, K. Marchal, J. Fostier, "Dynamic partitioning of search patterns for approximate pattern matching using search schemes", iScience 24(7) (2021) 102687, Introduction.
