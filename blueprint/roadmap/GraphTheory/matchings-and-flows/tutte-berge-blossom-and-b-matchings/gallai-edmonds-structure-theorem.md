# Gallai–Edmonds structure theorem

In the Gallai–Edmonds partition $(D(G), A(G), C(G))$ of any finite simple graph, every component of $D(G)$ is factor-critical, every component of $C(G)$ has a perfect matching, every maximum matching matches $A(G)$ into distinct components of $D(G)$, and $A(G)$ attains the Tutte–Berge minimum.

Let $G = (V, E)$ be a finite simple undirected graph with Gallai–Edmonds partition $(D(G), A(G), C(G))$. Then:

1. Every connected component of the induced subgraph $G[D(G)]$ is factor-critical (hence has odd order).
2. Every connected component of $G[C(G)]$ has a perfect matching.
3. Every nonempty subset $S \subseteq A(G)$ has neighbors in at least $|S| + 1$ distinct connected components of $G[D(G)]$.
4. Every maximum matching $M$ of $G$ restricts to a perfect matching on $G[C(G)]$, induces a near-perfect matching (missing one vertex) on every component of $G[D(G)]$, and matches every vertex of $A(G)$ to a vertex in a distinct component of $G[D(G)]$.
5. The set $U = A(G)$ attains the Tutte–Berge optimum:

$$
\nu(G) = \frac{1}{2} \bigl( |V| + |A(G)| - c(G[D(G)]) \bigr),
$$

where $c(G[D(G)])$ is the number of connected components of $G[D(G)]$.

## Proof idea

The stability lemma shows that deleting any vertex $a \in A(G)$ decreases $\nu(G)$ by $1$ and leaves $D(G - a) = D(G)$, $A(G - a) = A(G) \setminus \{a\}$, and $C(G - a) = C(G)$. Inducting on $|A(G)|$ reduces to $A(G) = \emptyset$, where $D(G)$ and $C(G)$ are disjoint unions of components: on $C(G)$ every vertex is covered by every maximum matching (giving a perfect matching), while on each component $H$ of $D(G)$ Gallai's lemma shows that every $v \in V(H)$ satisfies $\nu(H - v) = \nu(H)$ and $\nu(H) = (|V(H)| - 1)/2$, so $H$ is factor-critical. Re-inserting $A(G)$ recovers properties (3)–(5).

## Depends on

- [Factor-critical graphs and the Gallai–Edmonds partition](factor-critical-graph.md)
- [Tutte–Berge maximum matching formula](tutte-berge-formula.md)

## Proof depends on

- [Factor-critical graphs and the Gallai–Edmonds partition](factor-critical-graph.md)
- [Tutte–Berge maximum matching formula](tutte-berge-formula.md)
- [Berge's lemma](../berge-s-lemma/berge.md)

## Sources

- T. Gallai, "Maximale Systeme unabhängiger Kanten", *Magyar Tudományos Akadémia Matematikai Kutató Intézetének Közleményei* 9 (1964), 401–413.
- J. Edmonds, "Paths, trees, and flowers", *Canadian Journal of Mathematics* 17 (1965), 449–467, <https://doi.org/10.4153/CJM-1965-045-4>
- L. Lovász and M. D. Plummer, *Matching Theory*, Annals of Discrete Mathematics 29, North-Holland, 1986 (reprinted AMS Chelsea, 2009), §3.2, Theorem 3.2.1, <https://doi.org/10.1090/chel/367>
