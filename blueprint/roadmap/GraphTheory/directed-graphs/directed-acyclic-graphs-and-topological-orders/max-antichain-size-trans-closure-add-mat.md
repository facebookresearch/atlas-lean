# Width of a finite DAG by matching

Let `G` be a digraph on a finite vertex type with no
directed cycle. Then the largest number of vertices no two of which are joined by a walk (the
maximum antichain size of the reachability order) plus the matching number of the bipartite
double cover `doubleCover (transClosure G)` of the transitive closure equals the number of
vertices.

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Methods, section "Proof of Dilworth's Theorem" (edges of the associated bipartite graph join `r` to `s` when there is a path from `r` to `s`); D. R. Fulkerson, "Note on Dilworth's decomposition theorem for partially ordered sets", Proceedings of the American Mathematical Society 7 (1956), 701-702.
