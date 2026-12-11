# Maximal repeat of a string

For a finite string `S` over an alphabet `σ`, a word `α` is a
maximal repeat of `S` when some pair of zero-based positions `p₁`, `p₂` makes `(p₁, p₂, α)` a
maximal repeated pair of `S`: two distinct occurrences of `α` whose left characters differ and
whose right characters differ, where the left character of the occurrence at position `0` is a
virtual start character `#` and the right character of an occurrence that ends `S` is a virtual
end character `†`, both outside `σ`.

## Sources

- A. J. Pinho, P. J. S. G. Ferreira, S. P. Garcia and J. M. O. S. Rodrigues, *On finding minimal absent words*, BMC Bioinformatics 10 (2009), 137, Definition 2.
