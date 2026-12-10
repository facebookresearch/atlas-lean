# Fully differentiated clones (Corollary 2.1 of Roshan, Jones and Greenman)

For
progenitor division probabilities `a, b, c ≥ 0` with `a + b + c = 1` and every clone size `n`,
the probability `P_{n,0}` that a clone of size `n` is fully differentiated is the weighted
Motzkin number given by the sum over `0 ≤ i ≤ ⌊(n-2)/2⌋` of
`binom(n-2, 2i) (binom(2i, i) - binom(2i, i-1)) a^i b^{n-2-2i} c^{i+1}`. The index set is
written `range (n / 2)`, which is empty for `n ≤ 1`, and `binom(m, -1) = 0`.

## Sources

- A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99, 20140654; preprint arXiv:1311.5769, Corollary 2.1.
