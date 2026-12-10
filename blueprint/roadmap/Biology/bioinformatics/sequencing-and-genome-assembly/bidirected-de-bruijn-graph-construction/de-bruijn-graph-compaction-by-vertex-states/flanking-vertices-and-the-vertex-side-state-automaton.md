# Flanking vertices and the vertex-side state automaton

**Setting.** Let $S$ be a collection of genome sequences and $G(S, k)$ its bidirected edge-centric de Bruijn graph: vertices are canonical $k$-mers (a $k$-mer identified with its reverse complement), each vertex $v$ has two sides (front and back), and each $(k+1)$-mer occurring in $S$, and only these, gives an edge joining a side of its prefix vertex to a side of its suffix vertex (two $k$-mers overlapping in $k-1$ letters are not joined unless such a $(k+1)$-mer occurs). A side to which a sequence of $S$ starts or ends (a sentinel side) is given an extra placeholder edge $\epsilon$.

**Side multiplicity.** Every side has at most four distinct non-$\epsilon$ incident edges, one for each base that can extend the $k$-mer on that side.

**Flanking vertices.** Let $p$ be a maximal unitig (maximal non-branching path) and $v$ an endpoint of $p$, entered through side $s^{\mathrm{in}}_v$, with opposite side $s^{\mathrm{out}}_v$. Then $p$ cannot be extended through $s^{\mathrm{out}}_v$ if

1. $s^{\mathrm{out}}_v$ has more than one incident edge (counting $\epsilon$), or
2. $s^{\mathrm{out}}_v$ has exactly one incident edge, joining it to a side $s_u$ of a vertex $u$, and $s_u$ has more than one incident edge.

Every vertex is therefore either *flanking* (an endpoint of its maximal unitig) or *internal*, and the maximal unitigs are the walks in $G(S, k)$ between flanking vertices, so compaction reduces to classifying vertices.

**Finite state per vertex.** For the classification, a side needs only one of five configurations: "exactly one distinct edge so far, extending by base $X \in \{A, C, G, T\}$" (four configurations) or "more than one distinct edge, or an $\epsilon$ edge". A vertex thus has $5 \times 5 = 25$ states, plus an initial unvisited state $q_0$. Treating each vertex as a deterministic finite automaton $(Q, \Sigma', \delta, q_0, Q')$ with $|Q| = 26$, whose input symbols are the (front, back) extension pairs seen at an occurrence of the $k$-mer in $S$, one pass over $S$ computes every final state. The transitions are monotone: a side in a singleton configuration either stays (same base seen again) or moves to the multi configuration (different base or sentinel), and the multi configuration is absorbing. The final state of $v$ and of its neighbours along a walk decide conditions 1–2, and a second pass over $S$ outputs each maximal unitig once.

## Remarks

Khan and Patro (2021, Section 4.2) state that an endpoint $v$ of a maximal unitig is flanking "as it is not possible to extend $p$ through $s_v^{out}$ while retaining itself a unitig, due to one of the following cases": multiple edges incident to $s_v^{out}$, or exactly one edge $(v, s_v^{out}, u, s_u)$ incident to $s_v^{out}$ with multiple edges incident to $s_u$. As a characterization of when a maximal unitig cannot be extended, these two cases fail when the single edge at $s_v^{out}$ returns to a vertex already on the unitig, as for an inverted loop (an edge joining a side of a vertex to that same side, such as the loop of the 4-mer CATG at the vertex ATG in their Figure 1a); the Expansion gives the complete criterion and an example.

## Expansion

A non-trivial unitig requires every internal step to leave a side with a single edge and enter a side with a single edge; condition 1 breaks the first requirement at $v$, condition 2 breaks the second at $u$, and for a single-$k$-mer unitig either condition prevents growth. Because the state set is finite and transitions only move toward "multi", the order in which occurrences are processed does not affect the final state, so the pass parallelizes over sequences with a sparse collection of access-locks guarding a per-vertex state table indexed by a minimal perfect hash of the $k$-mer set. The memory cost is a constant number of bits per distinct $k$-mer (five bits suffice for 26 states), independent of the number of edges, which is what lets the method compact graphs built from thousands of reference genomes.

Adding a third case makes the criterion a characterization (derived, not stated in the source): $p$ cannot be extended through $s^{\mathrm{out}}_v$ exactly when condition 1 or condition 2 holds, or $s^{\mathrm{out}}_v$ has exactly one incident edge and it joins $s^{\mathrm{out}}_v$ to a side of a vertex already on $p$ (for example a loop at $v$).

For example, take $S = \{\mathrm{AT}\}$ and $k = 1$. Both $1$-mers have canonical form A, so $G(S,1)$ has the single vertex A. The $2$-mer AT has the canonical prefix A and the non-canonical suffix T, so its edge joins the back side of A to the back side of A: an inverted loop. The front side of A is a sentinel side. The one-vertex path $(\mathrm{A})$ is a maximal unitig: it cannot be extended through the front side of A, a sentinel side, and the only edge at the back side of A returns to A, while a unitig is a path. Yet at that side neither condition 1 nor condition 2 holds: the back side has exactly one incident edge, the loop, and the side it leads to, the back side of A again, has exactly one incident edge. Only the third case explains why the unitig ends there.

## Sources

- J. Khan, R. Patro, "Cuttlefish: fast, parallel and low-memory compaction of de Bruijn graphs from large-scale genome collections", Bioinformatics 37 (Supplement 1) (2021) i177–i186, Sections 4.2 ("Flanking vertices of the maximal unitigs"), 4.3 ("A deterministic finite-state automaton model for vertices"), 4.5 and 4.7, <https://doi.org/10.1093/bioinformatics/btab309> (PMC8275350).
