# The rank test for right-maximality (Lemma 2)

For an order `k ≥ 1`, a finite string `S`
over a linearly ordered alphabet and a word `x` with `|x| ≥ k` that occurs in `S`, let `i` be the
first row of the suffix-array interval of `x` (zero-based). The interval of `x` is not a
subinterval of the interval of any right-maximal repeat of length `k` exactly when
`rank_1(B_r, i)` is even and `B_r[i] = 0`.

## Sources

- T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, Lemma 2.
