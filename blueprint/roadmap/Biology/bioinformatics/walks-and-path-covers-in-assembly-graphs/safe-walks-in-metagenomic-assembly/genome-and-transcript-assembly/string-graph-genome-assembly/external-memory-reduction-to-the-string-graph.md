# External-memory reduction to the string graph

This page concerns removing the redundant arcs of an overlap graph that is stored on disk, to obtain the string graph, when main memory holds only a bounded number of records. It asks how many records must be read or written to do this.

**Definitions.** Let $R$ be a substring-free set of reads (strings over $\{A,C,G,T\}$). Two reads $r_i,r_j$ *overlap* if a nonempty suffix $ov_{i,j}$ of $r_i$ equals a prefix of $r_j$; write $r_i=lx_{i,j}\,ov_{i,j}$ and $r_j=ov_{i,j}\,rx_{i,j}$, with left extension $lx_{i,j}$ and right extension $rx_{i,j}$.

- The **overlap graph** $G_O=(R,A)$ has an arc $(r_i,r_j)$ labeled $lx_{i,j}$ for every overlapping pair. Its arc set is $E(G_O)$, and $|E(G_O)|$ is the number of its arcs. The *assembly* of a path $r_{i_1},\dots,r_{i_k}$ is $lx_{i_1,i_2}\cdots lx_{i_{k-1},i_k}\,r_{i_k}$.
- An arc $(r_i,r_j)$ is **reducible** if another path from $r_i$ to $r_j$ has the same assembly $lx_{i,j}r_j$, and **irreducible** otherwise. Removing all reducible arcs gives the **string graph** $G_S$ (Myers), which has the same set of distinct path assemblies as $G_O$.
- The maximum indegree $d$ of $G_S$ is the largest number of arcs of $G_S$ that enter one read. A *record* is one stored arc entry or one entry of an auxiliary file, and $M$ is the number of records that fit in main memory.

**Theorem.** Once the overlap graph $G_O$ of $R$ has been computed, the irreducible arcs (that is, the string graph) can then be extracted from $G_O$ while reading or writing at most $3\,|E(G_O)|\,\lceil d/M\rceil$ records, where $d$ is the maximum indegree of $G_S$ and $M$ is the number of records that fit in main memory.

The reduction accesses disk only by sequential scans.

## Expansion

Reduction uses the characterization of reducible arcs in [Reducible-arc characterization in overlap graphs](reducible-arc-characterization-in-overlap-graphs.md). Arcs entering $r_j$ are processed by increasing length of $lx$, and an arc is transitive exactly when the reversed label interval of an already-kept arc contains its own. This is a nested-interval test that is done with a stack in one pass.

## Sources

- Paola Bonizzoni, Gianluca Della Vedova, Yuri Pirola, Marco Previtali, Raffaella Rizzi, "An External-Memory Algorithm for String Graph Construction", arXiv:1405.7520 (2014), Theorem 31, <https://doi.org/10.48550/arXiv.1405.7520>.
