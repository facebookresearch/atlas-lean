# Splicing graph

Read counts `weight u v` on ordered pairs of vertices together with a
source `source` and a sink `sink`, such that the junction graph of `weight` (an arc from `u` to
`v` exactly when `0 < weight u v`) is an `s`-`t` DAG for `s = source` and `t = sink`: it has no
directed cycle, every vertex is reachable from `source`, and `sink` is reachable from every
vertex.

## Sources

- J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang, *BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol. 12(2) (2016) e1004772, Methods (splicing graphs are directed acyclic graphs), Section 2 (edge weights) and Section 3 (the added source and sink).
