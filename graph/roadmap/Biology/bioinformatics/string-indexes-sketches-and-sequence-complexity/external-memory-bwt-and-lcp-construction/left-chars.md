# Left characters of a word in a string

For a finite string `S` over an alphabet `σ` with
decidable equality and a word `α`, the left characters of `α` form the finite set of the characters
`S[p - 1]` over the zero-based occurrences `p` of `α` in `S` (the positions `p ≤ |S|` at which `α`
is a prefix of `S` with its first `p` letters removed), where `S[p - 1]` is a virtual start
character `#` (here `none`) when `p = 0`.

## Sources

- A. J. Pinho, P. J. S. G. Ferreira, S. P. Garcia and J. M. O. S. Rodrigues, *On finding minimal absent words*, BMC Bioinformatics 10 (2009), 137, subsection "Basic definitions", the set of characters to the immediate left of the occurrences of `α`.
