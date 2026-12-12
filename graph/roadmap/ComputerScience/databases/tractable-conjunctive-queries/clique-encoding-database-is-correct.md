# A core holds in the clique-encoding database exactly when the graph has a k-clique

Let $q^*$, $k \ge 2$, $K = \binom{k}{2}$, the bijection $\varphi$, the onto minor map $\mu$ from the $(k \times K)$-grid to
the Gaifman graph $G_{q^*}$ and the simple graph $G$ be as in the
[definition of the clique-encoding database](clique-encoding-database-along-a-grid-minor.md), and let
$D = D(G, q^*, \mu)$. A $k$-clique of $G$ is a set of $k$ pairwise adjacent vertices.

1. The projection $\Pi$ is a homomorphism from $D$ to the canonical database of $q^*$, whose domain is the set of
   variables and constants of $q^*$ and whose facts are the atoms of $q^*$: it is the identity on the constants of $q^*$
   and maps every fact of $D$ to an atom of $q^*$.
2. If $G$ contains a $k$-clique, then $q^*(D)$ is true.
3. If $q^*$ is a core, that is, a core of itself (for homomorphisms that are the identity on constants), and $q^*(D)$
   is true, then $G$ contains a $k$-clique.

In particular, if $q^*$ is a core then $q^*(D)$ is true if and only if $G$ contains a $k$-clique.

## Depends on

- [Database encoding k-Clique along a grid minor of a query](clique-encoding-database-along-a-grid-minor.md)
- [Minimizations and cores of conjunctive queries](../conjunctive-queries/cores-and-minimization/minimizations-and-cores-of-conjunctive-queries.md)
- [Answers of a conjunctive query](../conjunctive-queries/answers-of-a-conjunctive-query.md)

## Proof depends on

- [Every conjunctive query has a core, and every core is a minimization](../conjunctive-queries/cores-and-minimization/every-conjunctive-query-has-a-core-and-cores-are-minimizations.md)
- [Minimizations of a conjunctive query are isomorphic](../conjunctive-queries/cores-and-minimization/minimizations-of-a-conjunctive-query-are-isomorphic.md)

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Lemma 23.5, Lemma 23.6 with Claims 23.7–23.9, and the statement in the proof of Lemma 23.6 that $\Pi$ is a
  homomorphism from $D$ to $q^*$ (pp. 196–198).
- M. Grohe, "The complexity of homomorphism and constraint satisfaction problems seen from the other side", *Journal of the ACM* 54(1), Article 1, 2007; author's copy dated 8 September 2006, archived at <https://web.archive.org/web/20070621145327/http://www2.informatik.hu-berlin.de/~grohe/pub/gro07.pdf>, Lemmas 10, 11 and 12 (numbering of the author's copy), for the structure $B(A, \mu, G)$.
- Neither source treats queries with constants; the three statements for them, with the database extended as on the
  definition page, are derived here.
