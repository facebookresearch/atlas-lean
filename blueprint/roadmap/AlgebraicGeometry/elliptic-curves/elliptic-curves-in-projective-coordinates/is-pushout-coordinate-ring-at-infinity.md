# The coordinate ring at infinity commutes with base change

Let `W` be a Weierstrass curve
over a commutative ring `R` and `S` a commutative `R`-algebra. The square of rings formed by
`R → S`, `R → B_W`, `S → B_{W_S}` and `B_W → B_{W_S}` is a pushout in `CommRingCat`, i.e.
`S ⊗[R] B_W ≅ B_{W_S}` with `B_W = R[z, w] / (h)`; the forward isomorphism is
`tensorCoordinateRingAtInfinityEquiv : S ⊗[R] B_W ≃ₐ[S] B_{W_S}`, and the proof uses its inverse
`B_{W_S} → S ⊗[R] B_W`.
