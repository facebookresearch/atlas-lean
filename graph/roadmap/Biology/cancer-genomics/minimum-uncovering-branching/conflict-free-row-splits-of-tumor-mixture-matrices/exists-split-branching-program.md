# From a conflict-free row split to a branching

One arithmetic program does the following
for every binary `m × n` matrix `M` with `k` distinct column supports and every conflict-free row
split `M'` of `M` with `m'` rows along a map `p`, given the input encoding of `EncodesOriginal` and
`M'` and `p` encoded from cell `66 + m n` as in `EncodesSplit`. It halts within
`400 (1 + m n + m' k²)` executed instructions, the final `halt` included, with a digraph `B` on the
column supports of `M` encoded from cell `0` as in `EncodesBranching`, where `B` is a branching of
the containment digraph of `M`, its number `|U(B)|` of uncovered pairs is at most `m'` and its
number `|I(B)|` of irreducible vertices is at most the number of distinct rows of `M'`.

## Sources

- Hujdurović, Husić, Milanič, Rizzi and Tomescu, "Perfect phylogenies via branchings in acyclic digraphs and a generalization of Dilworth's theorem", ACM Transactions on Algorithms 14 (2018), https://doi.org/10.1145/3182178; arXiv:1701.05492, Theorem 2.1 and Lemma 2.3. The program, its machine model and its bound, which has no matrix multiplication term, are derived here.
