# Estimated bits of a cascade filter

For a number `e` of non-node extensions per node and
the numbers `r i` of bits per stored element of the filters `Bᵢ₊₁`, `filterBits e r i` is the
source's estimate of the bits of `Bᵢ₊₁` per node: `r i` times the estimated size of `Tᵢ`, where
each filter `Bⱼ₊₁` has the false-positive rate `c ^ r j`.

## Sources

- K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, sections "Memory and time usage" and "Using different values of r for different filters". https://doi.org/10.1186/1748-7188-9-2
