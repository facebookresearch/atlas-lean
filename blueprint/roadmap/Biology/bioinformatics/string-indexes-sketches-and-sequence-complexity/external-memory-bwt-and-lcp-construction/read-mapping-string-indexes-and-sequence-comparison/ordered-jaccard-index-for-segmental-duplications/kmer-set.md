# k-mer set of a string

`kmerSet k s` is the set `K(s)` of the entries of `kmers k s`,
the length-`k` windows `(s.drop i).take k` of `s` with `i + k ≤ s.length`.

## Sources

- H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article 4, Methods, "Preliminaries" (the `k`-mer set `K(s)`).
