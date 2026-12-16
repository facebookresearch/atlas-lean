# Bloom filter storing a finite set

For a list `hashes` of hash functions
`α → {0, …, m - 1}` and a finite set `S ⊆ α`, `storeSet hashes S` is the Bloom filter with these
hash functions obtained from the empty filter by inserting every element of `S`. Insertions
commute (`insert_insert_comm`), so the order of the insertions does not matter.

## Sources

- K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section "Preliminaries". https://doi.org/10.1186/1748-7188-9-2
