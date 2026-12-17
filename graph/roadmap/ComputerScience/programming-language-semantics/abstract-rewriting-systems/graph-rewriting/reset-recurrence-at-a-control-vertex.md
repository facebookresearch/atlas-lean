# A reset rule recurs at one control vertex

Let $\mathcal R$ be the finite rule set of a double-pushout rewriting system on finite directed labeled graphs, and let $\rho \in \mathcal R$ be a distinguished rule. Fix two distinct vertex labels $l$ and $r$, and call a vertex with either label a control vertex. Suppose each rule has exactly one control vertex on its left-hand side and exactly one on its right-hand side. In a step, track the image of the left-hand control vertex as the image of the right-hand control vertex, even if the former is deleted and the latter is created. Track every other control vertex by its preserved copy in the result. Use the chosen rule application and its identification of the constructed graph with the next graph to make these correspondences. If no infinite derivation uses only rules in $\mathcal R \setminus \{\rho\}$, then in every infinite $\mathcal R$-derivation with chosen rule applications, some control vertex of the initial graph has infinitely many applications of $\rho$ to its successive tracked copies.

## Depends on

- [Double-pushout graph rewriting systems](double-pushout-graph-rewriting-systems.md)
- [Graph](graph.md)
- [Rule](rule.md)
- [Directly Derives](directly-derives.md)
- [System](system.md)

## Proof depends on

None.

## Sources

- Detlef Plump, "Termination of graph rewriting is undecidable", Fundamenta Informaticae 33(2), 201–209 (1998), doi:10.3233/FI-1998-33204, accepted version, Section 3, opening paragraph of the proof of Lemma 3.2.
