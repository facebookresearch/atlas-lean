# Breakpoint differential operator

For a rational polynomial $p$ in $u,s_1,s_2,\ldots$,
write $I$ for its positive variable indices and $D_i$ for differentiation in $s_i$. Put $a=0$
for co-oriented genes (`co` true) and $a=1$ otherwise. The operator sends $p$ to

$$
\sum_{i\in I}\left(i\sum_{j=1}^{i}s_j s_{i+1-j}+ (a i^2+u i)s_{i+1}\right)D_i p
+ (1+a)\sum_{i,j\in I}ij s_{i+j+1}D_iD_j p.
$$

## Sources

- [N. Alexeev, A. Pologova and M. A. Alekseyev, *Generalized Hultman Numbers and Cycle Structures of Breakpoint Graphs* (§3 Theorem 3.1 and §4 Theorem 4.1)](<https://doi.org/10.48550/arXiv.1503.05285>) (not read; unverified).
