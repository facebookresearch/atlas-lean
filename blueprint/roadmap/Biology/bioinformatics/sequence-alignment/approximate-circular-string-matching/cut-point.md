# Evenly spread cut points

For natural numbers $m$, $k$ and $i$, the $i$-th cut point of
the partition of a string of length $2m - 1$ into $2k + 4$ consecutive fragments is
$c_i = \lfloor i(2m-1)/(2k+4) \rfloor$, where $2m - 1$ is read as $0$ when $m = 0$. For
$i < 2k + 4$ the fragment between $c_i$ and $c_{i+1}$ has length $\lfloor (2m-1)/(2k+4) \rfloor$ or
$\lceil (2m-1)/(2k+4) \rceil$, the two lengths of the partition in the source's Lemma 3, which
does not fix their order.

## Sources

- C. Barton, C. S. Iliopoulos, S. P. Pissis, "Fast algorithms for approximate circular string matching", Algorithms for Molecular Biology 9 (2014) 9, Lemma 3.
