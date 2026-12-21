# Dehomogenization at `Y`

Let `W` be a Weierstrass curve over a commutative ring `R`, with
homogeneous coordinate ring `S_W = R[X, Y, Z] / (F)`,
`F = Y² Z + a₁ X Y Z + a₃ Y Z² - X³ - a₂ X² Z - a₄ X Z² - a₆ Z³`, graded by total degree. Then
the degree zero part `(S_W[1 / Y])₀` of the localization at `Y`
(`HomogeneousLocalization.Away`) is isomorphic as a ring to the coordinate ring at infinity
`B_W = R[z, w] / (h)`, `h = w + a₁ z w + a₃ w² - z³ - a₂ z² w - a₄ z w² - a₆ w³`. The
isomorphism sends `a / Y ^ n` to `a(z, 1, w)` (`awayYRingEquiv_mk`), in particular `X / Y ↦ z`
and `Z / Y ↦ w`; its inverse sends `z ↦ X / Y` and `w ↦ Z / Y`
(`awayYRingEquiv_xOverY`, `awayYRingEquiv_zOverY`, `awayYRingEquiv_symm_zAtInfinity`,
`awayYRingEquiv_symm_wAtInfinity`). It is compatible with the maps from `R`
(`awayYRingEquiv_algebraMap`); it is stated as a ring isomorphism since Mathlib puts no
`R`-algebra structure on `(S_W[1 / Y])₀`.

This is the identification of the chart `Y ≠ 0` of the projective curve with `Spec B_W`, with
`z = X / Y` and `w = Z / Y`. The source states this over a field with `Δ_W ≠ 0`; neither
hypothesis is used.

## Sources

- J. S. Milne, *Elliptic Curves*, second edition, World Scientific, 2021, author's version <https://jmilne.org/math/Books/EC2.pdf>, Chapter I, §4, p. 34 (a projective plane curve is the union of its standard affine charts); B. Conrad, *Minimal models for elliptic curves*, 2015, <http://math.stanford.edu/~conrad/papers/minimalmodel.pdf>, §2, (2.1), p. 2.
