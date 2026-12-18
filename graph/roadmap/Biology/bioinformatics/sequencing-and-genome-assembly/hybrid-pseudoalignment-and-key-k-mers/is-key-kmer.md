# Key `k`-mer

A word `v` is a key `k`-mer of the colored database `D` when (1) some
out-neighbour of `v` in the de Bruijn graph of `D` is the first `k`-mer of a sequence of `D`,
(2) `v` is the last `k`-mer of a sequence of `D`, (3) some out-neighbour of `v` has in-degree at
least `2`, or (4) `v` has out-degree at least `2`. Every key `k`-mer is a node
(`IsKeyKmer.mem_nodes`).

## Sources

- J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*, Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.3, Cases 1 to 4.
