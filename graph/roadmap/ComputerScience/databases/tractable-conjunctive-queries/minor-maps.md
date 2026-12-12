# Minor maps

Let $H = (V', E')$ and $G = (V, E)$ be finite simple graphs. A *minor map* from $H$ to $G$ is a map
$\mu : V' \to 2^{V}$ such that

1. (M1) for every vertex $n$ of $H$, the set $\mu(n)$ is nonempty and connected in $G$, that is, the subgraph of $G$
   induced by $\mu(n)$ is connected;
2. (M2) the sets $\mu(n)$, for the vertices $n$ of $H$, are pairwise disjoint;
3. (M3) for every edge $\{n_1, n_2\} \in E'$ there are vertices $n_1' \in \mu(n_1)$ and $n_2' \in \mu(n_2)$ with
   $\{n_1', n_2'\} \in E$.

A minor map is *onto* if, in addition, the sets $\mu(n)$, for the vertices $n$ of $H$, cover $V$, so that they form a
partition of $V$.

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, the definition of minor maps (conditions M1, M2 and M3) and of onto minor maps (p. 194).
- M. Grohe, "The complexity of homomorphism and constraint satisfaction problems seen from the other side", *Journal of the ACM* 54(1), Article 1, 2007; author's copy dated 8 September 2006, archived at <https://web.archive.org/web/20070621145327/http://www2.informatik.hu-berlin.de/~grohe/pub/gro07.pdf>, Section 2.3 (minor maps of graphs, and onto minor maps).
