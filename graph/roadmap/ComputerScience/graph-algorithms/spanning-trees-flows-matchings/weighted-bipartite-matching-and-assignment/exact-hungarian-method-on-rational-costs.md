# An exact implementation of the Hungarian method on rational costs

Consider the following implementation for an $n \times n$ cost matrix $w$ with rational (in particular, integer) entries, working with exact rational arithmetic. If $n = 0$ it returns the empty assignment with empty potentials. Otherwise its state is a partial matching $M$ of rows to columns and rational potentials $u, v$; it starts from $M = \emptyset$, $u_i = \min_j w_{ij}$ and $v = 0$. Each of $n$ phases works in the residual graph of the current state: an edge from row $i$ to column $j$ of length $w_{ij} - u_i - v_j$ for each pair not in $M$, and an edge from column $j$ to row $i$ of length $0$ for each pair in $M$. It computes the shortest distance $d$ from the set of unmatched rows to every vertex (all vertices are reachable before the last phase, since the cost matrix is complete), picks an unmatched column $j^*$ of minimum distance, augments $M$ along a shortest simple path from an unmatched row to $j^*$, and sets $u'_i = u_i - d(\text{row } i)$ and $v'_j = v_j + d(\text{column } j)$, all distances taken in the residual graph before augmentation. Then: (1) after every phase $u_i + v_j \le w_{ij}$ for all $i, j$, with equality on $M$, and $|M|$ has grown by one; in particular $d(\text{row } i) = d(\text{column } j)$ for each matched pair before augmentation, and every forward edge of the augmenting path becomes tight; (2) after $n$ phases $M$ is a permutation $\sigma$, and the exact check of $u_i + v_j \le w_{ij}$ for all pairs and of $u_i + v_{\sigma(i)} = w_{i\sigma(i)}$ for all rows, $n^2 + n$ rational comparisons, succeeds; (3) for any permutation $\sigma$ and rational $u, v$ passing that check, $\sigma$ minimizes $\sum_i w_{i\tau(i)}$ over all permutations $\tau$ when the costs are read as real numbers (the check alone does not verify that $\sigma$ is a permutation: with $w = \begin{pmatrix} 0 & 1 \\ 0 & 1 \end{pmatrix}$, $u = v = 0$, the map sending both rows to the first column passes every comparison); (4) the implementation performs $O(n^3)$ rational additions, subtractions and comparisons in total.

## Proof depends on

- [Dual certificate for the assignment problem](dual-certificate-for-the-assignment-problem.md): clause (3): the certificate for real costs.
- [Dense Dijkstra's algorithm](../../shortest-paths/dijkstra-s-algorithm/dijkstra.md)
- [Dijkstra's distance is infinite exactly at unreachable vertices](../../shortest-paths/dijkstra-s-algorithm/dijkstra-distance-eq-none-iff.md)
- [Dijkstra's finite distances are lower bounds on walk weights](../../shortest-paths/dijkstra-s-algorithm/dijkstra-distance-minimal.md)
- [Dijkstra's path reconstruction fails exactly at infinite distance](../../shortest-paths/dijkstra-s-algorithm/dijkstra-path-to-eq-none-iff.md)
- [Reconstructed Dijkstra paths are simple and have the output weight](../../shortest-paths/dijkstra-s-algorithm/dijkstra-path-to-spec.md)
- [Running time of dense Dijkstra](../../shortest-paths/dijkstra-s-algorithm/dijkstra-time.md)
- [Subpaths of shortest paths are shortest paths](../../graph-algorithm-bounds/dijkstra-with-a-binary-heap/subpaths-of-shortest-paths.md)
- [Augmenting along a path (Hopcroft–Karp, Lemma 1)](../../../../GraphTheory/matchings-and-flows/maximum-matchings-blossoms-and-gallai-edmonds/berge-s-lemma/symm-diff-is-matching.md)

## Expansion

Verify clause (1) with the reduced lengths. For an unmatched edge the shortest-distance inequality $d(\mathrm{column}\ j)\le d(\mathrm{row}\ i)+w_{ij}-u_i-v_j$ preserves dual feasibility and is an equality along the augmenting path. Each previously matched row has just one incoming edge, the zero-length reverse of its matched edge, so its distance equals its matched column's. The update therefore preserves tightness on the retained edges and makes every new matched edge tight. After the last augmentation the dual certificate in clause (3) proves optimality; no intermediate optimality for the original costs is needed.

## Sources

- A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, CWI and University of Amsterdam, 2017, <https://homepages.cwi.nl/~lex/files/dict.pdf>, §3.5, Theorem 3.6 and the remark after it (potentials and Dijkstra)
