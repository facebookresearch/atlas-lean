# Distinguishing flanking k-mers over q letters number at most min(2q N_k, M_k)

Over an
alphabet of `q` letters, for a `k`-mer length `k`, target sequences `T` and a D-list `D`, where
`N_k` and `M_k` are the numbers of distinct `k`-mers of the sequences of `T` and of `D`: at most
`q` distinguishing flanking `k`-mers `x` precede a word `y` (`x.tail = y.dropLast`), and at most
`q - 1` when a `k`-mer of a sequence of `T` precedes `y`; at most `q` follow `y`
(`x.dropLast = y.tail`), and at most `q - 1` when a `k`-mer of a sequence of `T` follows `y`; and
there are at most `min(2 q N_k, M_k)` DFKs.

## Sources

- D. K. Sullivan et al., *Accurate quantification of nascent and mature RNAs from single-cell and single-nucleus RNA-seq*, Nucleic Acids Research 53(1) (2025), gkae1137, Materials and methods, "Generating DFKs", Lemma 1 (the `O(min(N_k, M_k))` space bound over four letters) and its proof, whose bound `min(6 N_k, M_k)` assumes that every `k`-mer of the de Bruijn graph has a neighbour in it on each side.
