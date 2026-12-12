# Database encoding k-Clique along a grid minor of a query

Let $q^*$ be a Boolean conjunctive query, possibly with constants, and let $G_{q^*}$ be its Gaifman graph: its vertices
are the variables of $q^*$ (constants are not vertices), with an edge between two distinct variables when they occur
together in an atom of $q^*$. For $n, m \ge 1$, the $(n \times m)$-grid is the graph with vertex set $[n] \times [m]$,
where $[n] = \{1, \dots, n\}$, and with the edges $\{(i, j), (i + 1, j)\}$ for $1 \le i < n$, $1 \le j \le m$, and
$\{(i, j), (i, j + 1)\}$ for $1 \le i \le n$, $1 \le j < m$.

Let $k \ge 2$ and $K = \binom{k}{2}$ (for $k = 1$ the grid would have no vertices, since $K = 0$), fix a bijection
$\varphi$ from $[K]$ to the set of two-element subsets of $[k]$, and let $\mu$ be an onto [minor map](minor-maps.md) from the $(k \times K)$-grid to $G_{q^*}$. For a simple graph
$G = (V, E)$, the database $D = D(G, q^*, \mu)$ over the schema of $q^*$ is defined as follows.

- Its domain consists of the constants of $q^*$ and of the tuples
  $(v, e, i, p, x) \in V \times E \times [k] \times [K] \times \mathrm{var}(q^*)$ such that $v \in e$ holds exactly when
  $i \in \varphi(p)$, and $x \in \mu(i, p)$; the tuples are distinct from the constants.
- Let $\Pi$ be the projection that sends $(v, e, i, p, x)$ to $x$ and every constant of $q^*$ to itself, applied to tuples
  entry by entry. For every atom $R(\bar u)$ of $q^*$, the database $D$ contains every fact $R(\bar b)$ with
  $\Pi(\bar b) = \bar u$ such that any two entries $b = (v, e, i, p, x)$ and $b' = (v', e', i', p', x')$ of $\bar b$ that
  are not constants satisfy

    - (C1) if $i = i'$ then $v = v'$, and
    - (C2) if $p = p'$ then $e = e'$.

  The database $D$ has no other facts.

The database also depends on the choice of $\varphi$.

## Depends on

- [Minor maps](minor-maps.md)
- [Treewidth of a conjunctive query](treewidth-of-a-conjunctive-query.md)
- [Answers of a conjunctive query](../conjunctive-queries/answers-of-a-conjunctive-query.md)

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, the grid graphs (p. 193) and the construction of $D(G, q^*, \mu)$ (pp. 195–196).
- M. Grohe, "The complexity of homomorphism and constraint satisfaction problems seen from the other side", *Journal of the ACM* 54(1), Article 1, 2007; author's copy dated 8 September 2006, archived at <https://web.archive.org/web/20070621145327/http://www2.informatik.hu-berlin.de/~grohe/pub/gro07.pdf>, Section 4, the structure $B(A, \mu, G)$ and the projection $\Pi$, there for a connected structure $A$ in place of
  the query $q^*$.
- Neither source treats constants: the book builds the domain from $\mathrm{Dom}(q^*)$ and Grohe works with relational
  structures. Their treatment here, with the constants of $q^*$ as elements of $D$ fixed by $\Pi$ and with (C1) and (C2)
  imposed only on entries that are not constants, is derived here.
