# The optimal false-positive rate is `c ^ r`

For a Bloom filter with `m > 0` bits storing
`n > 0` elements, the exponential approximation `(1 - exp (-κ n / m)) ^ κ` of its false-positive
rate at the optimal number `κ = (m / n) log 2` of hash functions is `c ^ r`, where `r = m / n` is
the number of bits per stored element.

## Sources

- K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section "Preliminaries", Eq. (2). https://doi.org/10.1186/1748-7188-9-2
