# Nodes of the de Bruijn graph of a colored database

For a colored database `D`, a list
of sequences each paired with its color, `nodes k D` is the set of distinct `k`-mers of the
sequences of `D`: the node set of the node-centric de Bruijn graph of order `k`, whose edges are
`deBruijnAdj (nodes k D)`.

## Sources

- J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*, Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 2 (node-centric de Bruijn graph).
