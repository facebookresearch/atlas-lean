# Base of the optimal Bloom filter false-positive rate

`fpBase` is the number
`c = (1 / 2) ^ log 2 = exp (-(log 2) ^ 2) ≈ 0.6185` (`fpBase_eq_exp` and `fpBase_mem_Ioo`): a
Bloom filter with `r` bits per stored element and the optimal number `r log 2` of hash functions
has the false-positive rate `(1 / 2) ^ (r log 2) = c ^ r` in the exponential approximation
(`expApprox_at_optimum_eq_fpBase_rpow`).

## Sources

- K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section "Preliminaries", Eqs. (1) and (2). https://doi.org/10.1186/1748-7188-9-2
