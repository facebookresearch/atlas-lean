# Enclosing character pairs of a word in a string

For a finite string `S` over an alphabet
`σ` with decidable equality and a word `α`, the enclosing pairs of `α` form the finite set of
pairs `(S[p - 1], S[p + |α|])` over the zero-based occurrences `p` of `α` in `S` (the positions
`p ≤ |S|` at which `α` is a prefix of `S` with its first `p` letters removed), where `S[p - 1]` is
a virtual start character `#` (here `none`) when `p = 0` and `S[p + |α|]` is a virtual end
character `†` (here `none`) when `p + |α| = |S|`.

## Sources

- A. J. Pinho, P. J. S. G. Ferreira, S. P. Garcia and J. M. O. S. Rodrigues, *On finding minimal absent words*, BMC Bioinformatics 10 (2009), 137, subsection "Basic definitions", the set of enclosing pairs defined before Definition 1.
