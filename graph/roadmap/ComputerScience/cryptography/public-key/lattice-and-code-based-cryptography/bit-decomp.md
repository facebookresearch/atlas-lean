# Bit decomposition

For a vector of `ℓ` coordinates over `ℤ/(2^w)`, entry `(i, j)` is
the `j`th binary bit of the canonical representative of coordinate `i`, as a residue, with the
least significant bit first and missing high bits set to zero. The output has no entries if
`w = 0` or `ℓ = 0`.
This is the width-`w` variant of `BitDecomp` in Gentry–Sahai–Waters, CRYPTO 2013, §1.3.
