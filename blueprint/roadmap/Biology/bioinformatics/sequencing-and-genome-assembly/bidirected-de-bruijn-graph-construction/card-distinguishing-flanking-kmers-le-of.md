# Distinguishing flanking k-mers number at most min(8 N_k, M_k)

Over a four-letter
alphabet such as `{A, C, G, T}`, for a `k`-mer length `k`, target sequences `T` and a D-list `D`,
where `N_k` and `M_k` are the numbers of distinct `k`-mers of the sequences of `T` and of `D`:
each `k`-mer `y` of a sequence of `T` is preceded (`x.tail = y.dropLast`) by at most four
distinguishing flanking `k`-mers `x`, and by at most three when a `k`-mer of a sequence of `T`
precedes it, and is likewise followed (`x.dropLast = y.tail`) by at most four, and by at most
three when a `k`-mer of a sequence of `T` follows it; there are at most `min(8 N_k, M_k)` DFKs,
hence at most `8 min(N_k, M_k)`, so their number is `O(min(N_k, M_k))` with constant `8`.

## Sources

- D. K. Sullivan et al., *Accurate quantification of nascent and mature RNAs from single-cell and single-nucleus RNA-seq*, Nucleic Acids Research 53(1) (2025), gkae1137, Materials and methods, "Generating DFKs", Lemma 1 (the `O(min(N_k, M_k))` space bound) and its proof, whose bound `min(6 N_k, M_k)` assumes that every `k`-mer of the de Bruijn graph has a neighbour in it on each side; without that assumption, the bound here has `8` in place of `6`.
