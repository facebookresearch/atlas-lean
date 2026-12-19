# Alignment-free homology mapping

Whole-genome homology maps and split-read mappings can be computed without full alignment by estimating, from sampled k-mers, which substrings of a query align to a reference at a given identity. The fragment-seeding results, which split the query into fragments to find the long local alignments, are on the pages of [Fragment seeding for long local alignments](../../../fragment-seeding-for-long-local-alignments/README.md), starting from [Fragment-seeding sensitivity](../../../fragment-seeding-for-long-local-alignments/fragment-seeding-sensitivity.md). A plane-sweep filter keeps exactly the mappings that are not dominated by higher-scoring ones along the query.

- [Plane-sweep filtering of dominated alignment segments](plane-sweep-filtering-of-dominated-alignment-segments.md)
