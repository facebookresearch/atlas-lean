# Clone-size-indexed progenitor counts (Theorem 2.1 of Roshan, Jones and Greenman)

For
progenitor division probabilities `a, b, c ≥ 0` with `a + b + c = 1`, every clone size `n` and
every progenitor count `k ≥ 1`, `P_{n,k}` is the sum over `0 ≤ i ≤ ⌊(n-k)/2⌋` of
`binom(n-1, k+2i-1) (binom(k+2i-1, i) - binom(k+2i-1, i-1)) a^{k+i-1} b^{n-k-2i} c^i`.
The index set is written `range ((n + 2 - k) / 2)`, which is empty when `n < k`, and
`binom(m, -1) = 0`.

## Sources

- A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99, 20140654; preprint arXiv:1311.5769, Theorem 2.1.
