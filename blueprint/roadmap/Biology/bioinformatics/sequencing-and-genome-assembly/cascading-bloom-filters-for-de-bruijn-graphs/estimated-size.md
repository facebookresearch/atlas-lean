# Estimated sizes of the cascade sets

For a number `e` of non-node extensions per node and
the false-positive rates `q i` of the filters `Bᵢ₊₁`, `estimatedSize e q i` is the source's
estimate of `|Tᵢ| / |T₀|`: `1` for `T₀`, `e q 0` for the critical false positives `T₁`, and
`q (i + 1)` times the estimate for `Tᵢ` for `Tᵢ₊₂`, the elements of `Tᵢ` that `Bᵢ₊₂` accepts.

## Sources

- K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section "Memory and time usage". https://doi.org/10.1186/1748-7188-9-2
