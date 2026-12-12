# Right extensions of a word

For a word `u` over a finite alphabet `Σ`, the right
extensions of `u` are the words `u.tail ++ [a]` for `a ∈ Σ`: delete the first letter of `u` and
append a letter. For a `k`-mer `u` with `k ≥ 1` they are the `k`-mers whose length-`(k - 1)`
prefix is the length-`(k - 1)` suffix of `u` (`mem_rightExtensions_iff`).

## Sources

- K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section "Preliminaries". https://doi.org/10.1186/1748-7188-9-2
