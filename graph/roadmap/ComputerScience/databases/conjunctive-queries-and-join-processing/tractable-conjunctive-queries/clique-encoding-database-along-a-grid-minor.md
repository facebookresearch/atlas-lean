# Database encoding k-Clique along a grid minor of a query

Let $q^*$ be a Boolean conjunctive query without constants, and let $G_{q^*}$ be its Gaifman graph: its vertices are the variables of $q^*$, with an edge between two distinct variables when they occur together in an atom of $q^*$. For $n, m \ge 1$, the $(n \times m)$-grid is the graph with vertex set $[n] \times [m]$, where $[n] = \{1, \dots, n\}$, and with the edges $\{(i, j), (i + 1, j)\}$ for $1 \le i < n$, $1 \le j \le m$, and $\{(i, j), (i, j + 1)\}$ for $1 \le i \le n$, $1 \le j < m$.

Let $k \ge 2$ and $K = \binom{k}{2}$, fix a bijection $\varphi$ from $[K]$ to the set of two-element subsets of $[k]$, and let $\mu$ be an [onto minor map](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/onto-minor-maps.md) from the $(k \times K)$-grid to $G_{q^*}$. For a finite simple graph $G = (V, E)$, the database $D = D(G, q^*, \mu)$ over the schema of $q^*$ is defined as follows.

- The entries of its facts are taken from the set of tuples $(v, e, i, p, x) \in V \times E \times [k] \times [K] \times \mathrm{var}(q^*)$ such that $v \in e$ holds exactly when $i \in \varphi(p)$, and $x \in \mu(i, p)$. The active domain of $D$ consists only of the tuples that occur in its facts; it can be smaller than this set, and empty even if the set is not.
- Let $\Pi$ be the projection that sends $(v, e, i, p, x)$ to $x$, applied entry by entry. For every atom $R(\bar u)$ of $q^*$, the database $D$ contains every fact $R(\bar b)$ with $\Pi(\bar b) = \bar u$ such that any two entries $b = (v, e, i, p, x)$ and $b' = (v', e', i', p', x')$ of $\bar b$ satisfy

    - (C1) if $i = i'$ then $v = v'$, and
    - (C2) if $p = p'$ then $e = e'$.

  The database $D$ has no other facts.

The database also depends on the choice of $\varphi$.

## Depends on

- [Onto minor maps](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/onto-minor-maps.md)
- [Treewidth of a conjunctive query](treewidth-of-a-conjunctive-query.md)
- [Answers of a conjunctive query](../conjunctive-queries/answers-of-a-conjunctive-query.md)

## Proof depends on

None.

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, the grid graphs (p. 193) and the construction of $D(G, q^*, \mu)$ (pp. 195–196).
- M. Grohe, "The complexity of homomorphism and constraint satisfaction problems seen from the other side", *Journal of the ACM* 54(1), Article 1, 2007; author's copy dated 8 September 2006, archived at <https://web.archive.org/web/20070621145327/http://www2.informatik.hu-berlin.de/~grohe/pub/gro07.pdf>, Section 4, the structure $B(A, \mu, G)$ and the projection $\Pi$.
