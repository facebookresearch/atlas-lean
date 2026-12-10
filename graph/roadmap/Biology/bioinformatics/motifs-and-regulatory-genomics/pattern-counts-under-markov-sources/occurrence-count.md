# Occurrences of a pattern after the first `m` letters

For a language `W` over an alphabet
`A` (the pattern), `m : ℕ` and a text `x = x₁ ⋯ x_ℓ`, `occurrenceCount W m x` is the number of
positions `i` with `m < i ≤ ℓ` such that `x₁ ⋯ xᵢ ∈ A* W`, that is, such that an occurrence of a
word of `W` ends at position `i`. Occurrences ending within the first `m` letters are not counted.

## Sources

- G. Nuel and J.-G. Dumas, arXiv:1006.3246v4 (2012), Section 2.3, Eq. (1) and footnote 4.
