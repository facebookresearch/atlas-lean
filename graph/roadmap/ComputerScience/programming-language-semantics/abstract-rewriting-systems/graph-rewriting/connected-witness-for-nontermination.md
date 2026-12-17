# Connected witnesses for graph rewriting nontermination

Let $\mathcal{G}$ be a double-pushout graph rewriting system with finitely many rules on finite directed graphs over fixed finite sets of vertex and edge labels. Assume that the left- and right-hand sides of every rule are connected, meaning that each has at least one vertex and any two of its vertices can be joined by a path when edge directions and labels are ignored. Write $G\Rightarrow_{\mathcal{G}}H$ for a single step of the system. If there is an infinite sequence $G_0\Rightarrow_{\mathcal{G}}G_1\Rightarrow_{\mathcal{G}}\cdots$, then there is an infinite sequence $H_0\Rightarrow_{\mathcal{G}}H_1\Rightarrow_{\mathcal{G}}\cdots$ in which every $H_j$ is connected.

## Depends on

- [Graph](graph.md)
- [Rule](rule.md)
- [System](system.md)
- [Step](step-2.md)

## Proof depends on

- [Directly Derives](directly-derives.md)
- [Dangling](dangling.md)
- [Deletion](deletion.md)
- [Addition](addition.md)

## Sources

- Detlef Plump, "Termination of graph rewriting is undecidable", *Fundamenta Informaticae* 33(2), 201–209 (1998), doi:10.3233/FI-1998-33204, Section 3, proof of Lemma 3.4, opening connected-component argument; Section 2, construction of a direct derivation.
