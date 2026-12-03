# Kgram Hashes

The hashes of the `k`-grams of a document `u`: at `i`, `g` applied to entry `i` of
`Cslib.Bioinformatics.Assembly.DeBruijn.kmers k u`, the `k`-gram `(u.drop i).take k` starting at
position `i ≤ |u| - k` (the `range` and `map` in `kmers` give it length `|u| + 1 - k`).
