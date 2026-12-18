# Pigeonhole principle for approximate pattern matching

Let $T$ be a text over a linearly
ordered alphabet, $k$ a natural number and $P = P_0 P_1 \cdots P_k$ a pattern split into $k + 1$
consecutive, possibly empty, parts, part $P_i$ starting at position $s_i = |P_0 \cdots P_{i-1}|$
of $P$. Write $\mathrm{occ}(P_i)$ for the positions of $T$ that the FM index of $T$ reports for
$P_i$: the entries $\mathrm{SA}[sp], \dots, \mathrm{SA}[ep - 1]$ of the suffix array of $T$ with a
sentinel appended, for the row interval $[sp, ep)$ that FM-index backward search for $P_i$
returns on the Burrows–Wheeler transform of $T$.

* Hamming distance: if $j + |P| \le |T|$ and $P$ differs from the factor $T[j, j + |P|)$ in at
  most $k$ positions, then some part $P_i$ occurs exactly in $T$ at the position $j + s_i$ where
  it lies in that occurrence, and $j + s_i \in \mathrm{occ}(P_i)$.
* Edit distance: if $a \le b \le |T|$, the factor $T[a, b)$ is at edit distance at most $k$ from
  $P$ if and only if there are an index $i$ and pieces $W_0, \dots, W_k$ such that
  $T[a, b) = W_0 W_1 \cdots W_k$, $W_i = P_i$, $\sum_l d(P_l, W_l) \le k$ for the edit distance
  $d$, the part $P_i$ occurs exactly in $T$ at the position $q = a + |W_0 \cdots W_{i-1}|$, and
  $q \in \mathrm{occ}(P_i)$.

Hence every occurrence with at most $k$ errors is found by matching each part exactly with the
FM index and extending each exact hit approximately to the whole pattern, for edit distance with
one piece of text for each other part and at most $k$ errors in all; and for edit distance every
such extension is an occurrence. An empty part occurs at every position $q \le |T|$.

## Sources

- L. Renders, K. Marchal, J. Fostier, "Dynamic partitioning of search patterns for approximate pattern matching using search schemes", iScience 24(7) (2021) 102687, Introduction.
