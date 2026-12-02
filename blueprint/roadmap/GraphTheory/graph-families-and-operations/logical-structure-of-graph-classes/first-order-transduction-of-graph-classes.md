# First-order transductions of graph classes

A first-order transduction produces new graphs from old ones by colouring vertices, redefining adjacency with a fixed first-order formula and passing to induced subgraphs; it is the yardstick by which structural graph theory measures how complicated a class of graphs is.

A *$c$-coloured graph* is a graph together with unary predicates $C_1, \dots, C_c$ assigning colours to its vertices. For a $c$-coloured graph $G$ and a first-order formula $\varphi(x, y)$ in the signature of adjacency $E$ and the colour predicates, let $\varphi(G)$ be the graph with vertex set $V(G)$ in which distinct $u, v$ are adjacent when $G \models \varphi(u, v) \vee \varphi(v, u)$. For a class $\mathcal{C}$ of coloured graphs write $\varphi(\mathcal{C}) = \{\varphi(G) : G \in \mathcal{C}\}$; this is the (one-dimensional, domain-preserving) *interpretation* of $\mathcal{C}$ via $\varphi$. A graph class $\mathcal{C}$ *transduces* a graph class $\mathcal{D}$ if there are $c \ge 1$, a class $\widehat{\mathcal{C}}$ obtained by $c$-colouring graphs of $\mathcal{C}$, and a formula $\varphi(x, y)$ such that every graph in $\mathcal{D}$ is an induced subgraph of some graph in $\varphi(\widehat{\mathcal{C}})$.

Examples: $\varphi(x, y) = \neg E(x, y)$ gives complements and $\varphi(x, y) = \exists z\,(E(x, z) \wedge E(z, y))$ gives squares. The class of half-graphs $H_n$, with vertices $a_1, \dots, a_n, b_1, \dots, b_n$ and edges $a_i b_j$ for $i < j$, transduces the class of all disjoint unions of cliques: colour $b_i$ with colour $2$ when $i$ is the largest index of its block, and use $\varphi(x, y) = \forall z\,(C_2(z) \to (E(x, z) \leftrightarrow E(y, z)))$.

This notion neither copies vertices nor uses tuples of vertices as new vertices, unlike the higher-dimensional interpretations used for polyregular functions or MSO transductions with a copy set. Some papers use a richer notion, defined as compositions of atomic operations (extension by a defined relation, restriction to a defined set, reducts, copying, defined partial functions and nondeterministic unary lifts); for which classes the two notions are interchangeable is a question for those papers, not settled here.

## Depends on

None.

## Proof depends on

None.

## Expansion

Needs only graphs and first-order logic over coloured graphs. The half-graph example is a result and could have its own page; a separate page could present the richer atomic-operation notion and record, from a settling source, how it compares with this one.

## Sources

- S. Toruńczyk, "Flip-width: Cops and Robber on dense graphs", FOCS 2023, 663–700, [doi:10.1109/FOCS57990.2023.00045](https://doi.org/10.1109/FOCS57990.2023.00045); read in the full version [arXiv:2302.00352v3](https://arxiv.org/abs/2302.00352v3), whose numbering is cited here: Section 8.1, paragraphs "Colored graphs", "Interpretations" and "Transductions", and Example 8.1 (half-graphs transduce disjoint unions of cliques).
- J. Dreier and S. Toruńczyk, "Merge-width and first-order model checking", STOC 2025, 1944–1955, [doi:10.1145/3717823.3718259](https://doi.org/10.1145/3717823.3718259); read in the full version [arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1), whose numbering is cited here: Section 1, paragraph "Closure under interpretations and transductions" (the same notion, phrased as expanding by unary relations, choosing a vertex subset and redefining edges).
- J. Gajarský, S. Kreutzer, J. Nešetřil, P. Ossona de Mendez, M. Pilipczuk, S. Siebertz and S. Toruńczyk, "First-order interpretations of bounded expansion classes", ICALP 2018, LIPIcs 107, 126:1–126:14, [doi:10.4230/LIPIcs.ICALP.2018.126](https://doi.org/10.4230/LIPIcs.ICALP.2018.126): Section 2, paragraph "Transductions" and Definition 2.1 (transductions as compositions of atomic operations, including copying and unary lifts).
