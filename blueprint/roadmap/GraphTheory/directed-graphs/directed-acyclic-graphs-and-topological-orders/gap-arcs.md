# Arcs crossing a gap of a vertex order

For a digraph `G` on a finite type, a bijection
`σ : V ≃ Fin (Fintype.card V)` and a natural number `i`, the set of arcs `(u, v)` of `G` with
`σ u < i ≤ σ v`. When `σ` lists the vertices as `v₁, …, v_{|V|}` with `σ vₖ = k - 1`, these
are the arcs `(v_a, v_b)` with `a ≤ i < b`.

## Sources

- J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang, *BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol. 12(2) (2016) e1004772, Methods, Section 2 (edges crossing two consecutive nodes of a topologically ordered splicing graph).
