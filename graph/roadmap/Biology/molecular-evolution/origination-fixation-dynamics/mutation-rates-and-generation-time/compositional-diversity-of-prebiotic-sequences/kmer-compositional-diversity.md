# Kmer compositional diversity

Relative `k`-mer compositional diversity of a sequence, and pool entropy.

Let `s` range over sequences of length `L` on an alphabet of size `a`, with
`1 ≤ k < L`. Then the maximum `H_k^max(L)` is positive; every sequence has
relative diversity in `[0, 1]`, zero exactly when all its `k`-mer windows are
identical; and `H_1` is the Shannon entropy of the base composition. The
maximum is at most `log₂ min (a ^ k) (L - k + 1)`, with equality to
`log₂ (L - k + 1)` when `L - k + 1 ≤ a ^ k`, attained by a sequence with
pairwise distinct windows. For a pool of `N` unique sequences, the pool entropy
is zero exactly when all molecules are identical, is at most `log₂ N`, and
equals `log₂ N` when the `N` sequences are equally abundant.

The alphabet is `Fin a` with `2 ≤ a` (binary and nucleic-acid models); windows
are functions `Fin k → Fin a`, and `C_1` is identified with base composition
through evaluation at `0 : Fin 1`.

## Sources

- J. Derr, M. L. Manapat, S. Rajamani, K. Leu, R. Xulvi-Brunet, I. Joseph, M. A. Nowak and I. A. Chen, "Prebiotically plausible mechanisms increase compositional diversity of nucleic acid sequences", Nucleic Acids Research 40 (2012), 4711–4722, "Definitions and model", https://doi.org/10.1093/nar/gks065.
