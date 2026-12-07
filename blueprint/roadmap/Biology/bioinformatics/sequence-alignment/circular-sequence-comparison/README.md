# Circular sequence comparison

Circular genomes (mitochondrial DNA, plasmids, many viral and bacterial genomes) have no canonical start, so comparing two of them means optimizing over all rotations of one sequence. Alignment-free distances built from $q$-gram profiles, made local by splitting sequences into blocks, allow the best rotation to be found exactly in near-linear time.

- [Blockwise q-gram distance](blockwise-q-gram-distance.md)
- [Blockwise q-gram distance in linear time](blockwise-q-gram-distance-in-linear-time.md)
- [Naive algorithm for CSC in $O(m(m+n))$ time](naive-algorithm-for-csc-in-o-m-m-n-time.md)
- [Suffix-array exact CSC in $O(\beta m + n)$ time](suffix-array-exact-csc-in-o-beta-m-n-time.md)
- [Keys](keys.md)
- [Profile](profile.md)
- [Distance](distance.md)
- [Block](block.md)
- [Block Distance](block-distance.md)
- [Rotate](rotate.md)
- [Search Result](search-result.md)
- [Minimizing Rotation](minimizing-rotation.md)
