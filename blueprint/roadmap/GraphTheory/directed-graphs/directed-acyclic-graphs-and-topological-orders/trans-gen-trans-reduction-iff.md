# Walks of the transitive reduction

Let `G` be a digraph on a finite vertex type with no
directed cycle (`G.IsAcyclic`). For all vertices `a`, `b`, there is a walk of positive length
from `a` to `b` in `G.transReduction` if and only if there is one in `G`.

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction", Definition (Read graph) (an edge is omitted only when another path joins its endpoints); A. V. Aho, M. R. Garey and J. D. Ullman, "The transitive reduction of a directed graph", SIAM Journal on Computing 1(2) (1972), 131-137.
