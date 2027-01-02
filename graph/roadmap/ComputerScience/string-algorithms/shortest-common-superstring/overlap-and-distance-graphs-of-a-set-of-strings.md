# Overlap and distance graphs of a set of strings

Let $S = \{s_1, \dots, s_m\}$ be a finite nonempty [substring-free](shortest-superstring-greedy/substring-free.md) set of nonempty strings over a
finite alphabet. For strings $s$ and $t$, not necessarily distinct, the [overlap](shortest-superstring-greedy/overlap.md) $\mathrm{ov}(s, t)$ is the
length of the longest string $v$ with $s = uv$ and $t = vw$ for some nonempty strings $u$ and $w$; then $u$ is the *prefix*
$\mathrm{pref}(s, t)$ of $s$ with respect to $t$, and $d(s, t) = |\mathrm{pref}(s, t)| = |s| - \mathrm{ov}(s, t)$ is the
*distance* from $s$ to $t$. The overlap $\mathrm{ov}(s, s)$ of a string with itself is its *self-overlap*:
the length of the longest proper border of $s$, a nonempty proper prefix that is also a suffix, or $0$ if $s$ has none, but never $|s|$.
For two distinct strings of $S$ it makes no difference whether overlaps of full length are allowed. Such an overlap would make one of
them a substring of the other, so $\mathrm{ov}(s, t)$ is also their [largest overlap](string-overlap-and-merge/overlap.md), and merging
them along it gives their [merge](string-overlap-and-merge/merge.md).

The *distance graph* $G_S$ is the complete directed graph on the vertices $1, \dots, m$, with the $m^2$ edges $(i, j)$,
self-loops included, where edge $(i, j)$ has weight $d(s_i, s_j)$; the *overlap graph* is the same graph with the weights
$\mathrm{ov}(s_i, s_j)$. An *assignment* (cycle cover) of $G_S$ is a set of directed cycles of $G_S$ such that each vertex
lies in exactly one of them; its weight is the total weight of its edges, the weight $w(c)$ of a cycle $c$ being the total
weight of its edges. $\mathrm{CYC}(G_S)$ is the minimum weight of an assignment of $G_S$, and an assignment of that weight is
*optimal*. $\mathrm{TSP}(G_S)$ is the minimum weight of a Hamiltonian cycle of $G_S$, and
[$\mathrm{OPT}(S)$](shortest-superstring-greedy/opt-length.md) is the length of a shortest [common superstring](shortest-superstring-greedy/is-superstring.md) of $S$.

## Depends on

- [Substring Free](shortest-superstring-greedy/substring-free.md)
- [Overlap](shortest-superstring-greedy/overlap.md)
- [Is Superstring](shortest-superstring-greedy/is-superstring.md)
- [Opt Length](shortest-superstring-greedy/opt-length.md)

## Remarks

The source's claims beyond the statement above. Blum, Jiang, Li, Tromp and Yannakakis note that assuming $S$
substring-free loses no generality (Sec. 2, p. 3), and that the two weights of an edge $(i, j)$ add up to $|s_i|$ (Sec. 2,
p. 5).

## Sources

- A. Blum, T. Jiang, M. Li, J. Tromp and M. Yannakakis, "Linear approximation of shortest superstrings", *J. ACM* 41 (1994), 630–647, <https://doi.org/10.1145/179812.179818>, read in the authors' preprint <https://www.cs.cmu.edu/~avrim/Papers/superstring.pdf> (page numbers of the preprint): Sec. 2, pp. 3–5 (overlap, prefix, distance, self-overlap, the distance and overlap graphs), and Sec. 3, p. 7
  (assignments and $\mathrm{CYC}(G_S)$).
