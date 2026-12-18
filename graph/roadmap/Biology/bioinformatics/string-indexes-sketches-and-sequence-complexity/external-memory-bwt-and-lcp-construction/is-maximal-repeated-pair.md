# Maximal repeated pair of a string

For a finite string `S` over an alphabet `σ`, a word
`α` and zero-based positions `p₁` and `p₂`, the triple `(p₁, p₂, α)` is a maximal repeated pair
of `S` when `p₁ ≠ p₂`, both are occurrences of `α` (each is at most `|S|` and `α` is a prefix of
`S` with that many first letters removed), the characters left of the two occurrences differ, and
so do the characters right of them. The character left of position `p` is `S[p - 1]`, or a
virtual start character `#` outside `σ` when `p = 0`; the character right of an occurrence at `p`
is `S[p + |α|]`, or a virtual end character `†` outside `σ` when `p + |α| = |S|`.

## Sources

- A. J. Pinho, P. J. S. G. Ferreira, S. P. Garcia and J. M. O. S. Rodrigues, *On finding minimal absent words*, BMC Bioinformatics 10 (2009), 137, Definition 1.
