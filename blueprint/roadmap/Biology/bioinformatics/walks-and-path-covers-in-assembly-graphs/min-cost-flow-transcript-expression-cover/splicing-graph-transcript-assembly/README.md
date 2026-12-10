# Splicing-graph transcript assembly

RNA-seq reads from one gene can be summarized as a splicing graph: a directed acyclic graph whose nodes are maximal unbranched exonic segments and whose edges are observed splice junctions weighted by read depth. Transcript isoforms are then recovered as a set of source-to-sink paths that covers every edge and whose per-isoform abundances explain the junction depths.

- [Cut sets are maximal incompatible edge sets](cut-sets-are-maximal-incompatible-edge-sets.md)
- [Coverage bin-packing quadratic program](coverage-bin-packing-quadratic-program.md)
- [Trap-vertex bin-packing quadratic program](trap-vertex-bin-packing-quadratic-program.md)
- [Packing sweep yields an s–t edge path cover](packing-sweep-yields-an-s-t-edge-path-cover.md)
- [Linearizing the bin-packing quadratic program](linearizing-the-bin-packing-quadratic-program.md)
