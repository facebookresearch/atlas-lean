# Value oracle

For `x : ι → Fin m`, the matrix on `(ι × (Fin k → Bool)) × W` that maps
`|(i, b), w⟩` to `|(i, b ⊕ enc(xᵢ)), w⟩`, where `enc = binaryEnc k` and `⊕` is the bitwise
exclusive or of `k`-bit strings.
