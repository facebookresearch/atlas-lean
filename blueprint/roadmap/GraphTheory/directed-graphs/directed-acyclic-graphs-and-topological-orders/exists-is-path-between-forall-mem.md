# One path through a chain of vertices

Let `G` be a digraph on a finite vertex type with
no directed cycle, let `s`, `t` be vertices with `s` reaching `t`, and let `c` be a finite set of
vertices each reachable from `s` and reaching `t`, any two of which are joined by a walk in one
direction or the other. Then some path of `G` from `s` to `t` has every vertex of `c` as an
entry.

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction" (Algorithm 2, step 3: the chains are extended to paths from the source to the sink).
