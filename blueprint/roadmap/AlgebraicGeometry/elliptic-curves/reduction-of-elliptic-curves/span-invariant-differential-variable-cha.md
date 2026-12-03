# The integral structure on invariant differentials at a finite place

Let `R` be a discrete
valuation ring with fraction field `K`, let `W` be an elliptic Weierstrass curve over `K` and `C` a
variable change such that `W` and `W' = C • W` are both minimal Weierstrass equations over `R`.
Then the `R`-line spanned by the invariant differential `ω_{W'}` is the image of the `R`-line
spanned by `ω_W`: `R ω_{W'} = R ω_W`. So the `R`-line `R ω_W`, for a minimal equation `W`, does not
depend on the minimal equation chosen.

The differentials of `W` are the Kähler differentials `Ω¹_{A_W/K}` of its affine coordinate ring
`A_W` (`WeierstrassCurve.MvCoordinateRing`), as for `WeierstrassCurve.invariantDifferential`, and
`R ω_W = R ω_{W'}` is read through the isomorphism `Ω¹_{A_W/K} ≅ Ω¹_{A_{W'}/K}` induced by the
variable change (`WeierstrassCurve.kaehlerMapAlgHom` of `WeierstrassCurve.variableChangeEquiv`).

## Sources

- B. Conrad, "Minimal models for elliptic curves", notes, version of 21 November 2015, p. 6 (the preferred invariant differential of a planar equation, and Corollary 2.10 on the `R`-lines of invariant differentials of Weierstrass models).
