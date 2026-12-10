# Diploid paths and the size of the diploid path graph

**Diploid paths and the size of the diploid path graph** (Ebler, Haukness, Pesout, Marschall
and Paten, *Genome Biology* 20 (2019) 116, Methods, Lemma 1 and the bounds stated before it). Let
$G = (V_G, E_G)$ be the diploid path graph of an alignment matrix $M$ with $m$ rows and $n$
columns (`diploidPathGraph`).

1. A diploid path is a start-to-end path $D$ of $G$: a list of vertices from
$\mathrm{start} = (0, \emptyset, \emptyset)$ to $\mathrm{end} = (2n, \emptyset, \emptyset)$ in
which each vertex is joined to the next by an edge. Its bipartition is
$B_D = (B_D^1, B_D^2)$, where $B_D^1$ and $B_D^2$ are the unions of the first and of the second
parts of its vertices. The map $D \mapsto B_D$ is a bijection from the diploid paths onto the
bipartitions $(B^1, B^2)$ of the rows of $M$, the pairs of disjoint sets of rows with
$B^1 \cup B^2$ the set of all rows.
2. There are $2^m$ bipartitions of the rows of $M$.
3. With $\mathrm{maxCov} = \max_j |A_j|$ the largest number of rows active at a column, $G$ has
at most $2 + (2n - 1)\,2^{\mathrm{maxCov}}$ vertices and at most $2n\,2^{\mathrm{maxCov}}$
edges, the subtraction $2n - 1$ being that of `ℕ`, so that for $n = 0$ the vertex bound reads
$2$. (That $G$ then has one vertex, as $\mathrm{start} = \mathrm{end}$, and no edge follows from
the definition of `diploidPathGraph` and is not part of this theorem.)
