# Width truncation of a DNF

Let a DNF on independent uniform bits have $s$ terms,
each a conjunction of prescribed bit values on distinct coordinates. Delete every term of
width greater than $d$. The resulting width-$d$ DNF disagrees with the original with probability
at most $s/2^{d+1}$, including when there are no terms.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Proposition 4.9 and its proof, pp. 95–96, delete long terms to give an approximation of width $\log_2(s/\varepsilon)$ for $0<\varepsilon\le1$. The explicit error $s/2^{d+1}$ for an integer cutoff and the empty-family endpoint are proved here.
