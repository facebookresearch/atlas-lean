# P4-free graphs: induced disconnection criterion

This page concerns graphs in which no four vertices induce a path on four vertices. It asks how this property can be read off from the connectivity of the induced subgraphs of the graph and of their complements.

**Setting.** Let $\Gamma$ be a simple undirected graph with vertex set $V$. For a vertex subset $X \subseteq V$, the **induced graph** $\Gamma[X]$ has vertex set $X$ and as edges the edges of $\Gamma$ with both ends in $X$. Its **complement** $\overline{\Gamma[X]}$ has vertex set $X$ and as edges the pairs of distinct vertices of $X$ that are not edges of $\Gamma$. A graph is **disconnected** if its vertices can be split into two nonempty sets with no edge between them.

Four vertices $a, b, c, d$ **induce a path on four vertices** ($P_4$) if $ab$, $bc$, $cd$ are edges and $ac$, $bd$, $ad$ are not. A graph is **$P_4$-free**, or a **cograph**, if no four of its vertices induce a $P_4$.

**Lemma.** A graph $\Gamma$ is $P_4$-free if and only if, for every vertex subset $X$ with $|X| \ge 2$, the induced graph or its complement is disconnected.

## Sources

- M. Lafond, N. El-Mabrouk, "Orthology and paralogy constraints: satisfiability and consistency", BMC Genomics 15(Suppl 6) (2014) S12, Lemma 1, <https://doi.org/10.1186/1471-2164-15-s6-s12> (PMC4240720).
