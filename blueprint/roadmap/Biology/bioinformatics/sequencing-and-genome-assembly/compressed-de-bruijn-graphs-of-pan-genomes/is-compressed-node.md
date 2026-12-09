# Node of the compressed de Bruijn graph

For an order `k`, a finite string `S` over an
alphabet with decidable equality and a list `P` of words, `P` is a node of the compressed de Bruijn
graph of order `k` of `S` when it is a maximal non-branching chain: a nonempty list of nodes of the
de Bruijn graph of order `k` of `S` in which every step is merged (`Merges`), whose first node is
not entered by a merged step and whose last node is not left by one. The node is labeled by the
string `spell P` that its chain spells (`DeBruijn.spell`): its first `k`-mer followed by the last
letter of each later one.

## Sources

- T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section "Compressed de Bruijn graph" (merging non-branching chains of nodes).
