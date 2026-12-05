# Right characters of a word in a string

For a finite string `S` over an alphabet `σ` with
decidable equality and a word `α`, the right characters of `α` form the finite set of the
characters `S[p + |α|]` over the zero-based occurrences `p` of `α` in `S` (the positions `p ≤ |S|`
at which `α` is a prefix of `S` with its first `p` letters removed), where `S[p + |α|]` is a
virtual end character `†` (here `none`) when `p + |α| = |S|`.

## Sources

- A. J. Pinho, P. J. S. G. Ferreira, S. P. Garcia and J. M. O. S. Rodrigues, *On finding minimal absent words*, BMC Bioinformatics 10 (2009), 137, subsection "Basic definitions", the set of characters to the immediate right of the occurrences of `α`.
