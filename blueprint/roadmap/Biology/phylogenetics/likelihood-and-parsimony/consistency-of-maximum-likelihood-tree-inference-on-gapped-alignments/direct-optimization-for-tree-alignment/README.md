# Direct optimization for tree alignment

Heuristics for the tree alignment problem: given a tree whose leaves carry unaligned sequences, assign sequences to the internal vertices so that the sum of edit distances along edges is minimum (NP-hard). Direct optimization propagates compact sets of candidate ancestral sequences, encoded as strings over the power-set alphabet, in a post-order pass, and every cost it reports is achieved by an actual assignment.

- [RAG edit distance is realized by sequences](rag-edit-distance-is-realized-by-sequences.md)
- [Median property of the median RAG](median-property-of-the-median-rag.md)
- [Direct optimization cost is feasible](direct-optimization-cost-is-feasible.md)
- [Running time of direct optimization](running-time-of-direct-optimization.md)
- [Feasibility of Affine-DO tree costs](feasibility-of-affine-do-tree-costs.md)
- [Time complexity of Affine-DO](time-complexity-of-affine-do.md)
