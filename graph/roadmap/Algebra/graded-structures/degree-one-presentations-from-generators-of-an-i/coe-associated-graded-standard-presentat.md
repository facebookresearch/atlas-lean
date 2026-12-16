# Coe associated Graded Standard Presentation Of Span generator

Let `R` be a commutative ring, `I` an ideal and `g : Fin r → R` span `I`. For every
`i : Fin r`, the underlying total element of the `i`-th generator in
`associatedGradedStandardPresentationOfSpan I g hg` equals
`DirectSum.of I.adicGradedPiece 1 [g_i]`, where `[g_i]` is its initial form in `I/I²`.
The membership of `g i` in `I` follows from the spanning hypothesis.
