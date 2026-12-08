# Genus equals vertex cover number for acyclic intersection graphs

**Setting.** An RNA secondary structure on a linear backbone is a *linear chord diagram* $D$: a set of chords $c=(\ell,r)$, $\ell<r$, with distinct endpoints. Two chords $c_1,c_2$ with $\ell_1<\ell_2$ *cross* if $\ell_1<\ell_2<r_1<r_2$. The *intersection graph* $G$ of $D$ has the chords as vertices and an edge for each crossing pair. The *genus* of $D$ is

$$
\gamma(D)=\tfrac12\operatorname{rank}_{\mathbb Z_2}\mathrm{Adj}(G),
$$

half the rank over $\mathbb Z_2$ of the adjacency matrix of $G$. The *vertex cover number* $\beta(G)$ is the size of a minimum vertex cover of $G$.

**Theorem.** If the intersection graph $G$ of $D$ is acyclic (a forest), then $\gamma(D)=\beta(G)$.

## Remarks

Two chords $c_1,c_2$ with $\ell_1<\ell_2$ that do not cross *nest* if $\ell_1<\ell_2<r_2<r_1$, and are *independent* otherwise.

For general intersection graphs the two invariants differ; for example, for a $k$-crossing, whose intersection graph is the complete graph $K_k$, $\beta(K_k)=k-1$ while $\gamma=\lfloor k/2\rfloor$.

## Expansion

Ibrahim and Moore prove the theorem (Theorem 2.6) by induction on leaves. Write $\operatorname{rank}_2 F$ for the rank over $\mathbb Z_2$ of the adjacency matrix of a finite graph $F$; it suffices to show that $\operatorname{rank}_2 F=2\beta(F)$ for every finite forest $F$. Both sides are additive over disjoint unions, so $F$ may be taken to be a tree $T$ on $n$ vertices, and trees with $n\le 4$ are checked directly. For $n\ge 5$, each of two cases reduces $T$ to a smaller tree $T'$, for which $\operatorname{rank}_2 T'=2\beta(T')$ by induction.

- If a vertex $v$ has two leaf neighbors, let $T'$ be $T$ with one of them, $\ell$, deleted. The row and column of $\ell$ equal those of the other leaf neighbor of $v$, so $\operatorname{rank}_2 T=\operatorname{rank}_2 T'$. A minimum vertex cover of $T'$ may be chosen to contain $v$, which still has a leaf neighbor in $T'$; it then covers the edge $v\ell$, so $\beta(T)=\beta(T')$.
- Otherwise every vertex has at most one leaf neighbor, and the second vertex $v$ of a longest path has exactly two neighbors, a leaf $\ell$ and a vertex $w$. Let $T'=T-\{v,\ell\}$. Every vertex cover of $T$ contains $v$ or $\ell$ and restricts to a vertex cover of $T'$, and a minimum vertex cover of $T'$ together with $v$ covers $T$, so $\beta(T)=\beta(T')+1$. Subtracting the row of $\ell$ from the row of $w$, and then the column of $\ell$ from the column of $w$, sets the two entries of the edge $vw$ to $0$ and changes nothing else. The result is block diagonal, with the adjacency matrices of $T'$ and of the single edge $v\ell$ as blocks, so $\operatorname{rank}_2 T=\operatorname{rank}_2 T'+2$.

Applied to $G$, this gives $\gamma(D)=\tfrac12\operatorname{rank}_2 G=\beta(G)$. The interpretation is that for tree-like pseudoknot configurations the minimum number of chords whose removal makes the structure planar equals the topological genus, linking deletion-based pseudoknot counts to the genus filtration of topological RNA structures.

## Sources

- Rayan Ibrahim, Allison H. Moore, "Methods for Analyzing RNA Pseudoknots via Chord Diagrams and Intersection Graphs", arXiv:2512.19939: Section 2: Definitions 2.1 and 2.5, Theorem 2.6 and Remark 2.7. <https://doi.org/10.48550/arXiv.2512.19939>
