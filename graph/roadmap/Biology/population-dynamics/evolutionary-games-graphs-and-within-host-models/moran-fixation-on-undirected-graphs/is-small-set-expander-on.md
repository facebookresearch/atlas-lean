# Small-set expander on a vertex set

For a finite simple graph $G$, a set $U$ of $u$ vertices
and a natural number $d$, the induced graph $G[U]$ is a small-set expander of degree $d$ when every
vertex of $U$ has exactly $d$ neighbours in $U$, and every nonempty $S \subseteq U$ with
$|S| \le u^{1/3}$ has at least $d |S| / 4$ edges of $G[U]$ from $S$ to $U \setminus S$, counted as
$\sum_{v \in S} |N(v) \cap (U \setminus S)|$.

## Sources

- L. A. Goldberg, J. Lapinskas, J. Lengler, F. Meier, K. Panagiotou and P. Pfister, *Asymptotically optimal amplifiers for the Moran process*, Theoretical Computer Science 758 (2019) 73–93, numbering of arXiv:1611.04209v4 (the version read), Definition 4, which is stated there for a $d$-regular graph; the form for an induced graph $G[U]$ is introduced here, for its use on $G[V_3]$ in Definition 5.
