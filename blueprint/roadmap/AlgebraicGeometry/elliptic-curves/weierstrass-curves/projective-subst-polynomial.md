# The homogeneous Weierstrass polynomial after a variable change

Let `W` be a
Weierstrass curve over a commutative ring `R`, with homogeneous Weierstrass polynomial
`F_W = Y² Z + a₁ X Y Z + a₃ Y Z² - X³ - a₂ X² Z - a₄ X Z² - a₆ Z³` in `R[X, Y, Z]`
(`WeierstrassCurve.Projective.polynomial`, variables `X, Y, Z = 0, 1, 2`), and let
`C = (u, r, s, t)` be a variable change. Then, in `R[X, Y, Z]`,
`F_W(u² X + r Z, u³ Y + u² s X + t Z, Z) = u⁶ F_{C • W}(X, Y, Z)`.

## Sources

- J. S. Milne, *Elliptic Curves*, 2nd ed., author's version <https://jmilne.org/math/Books/EC2.pdf>, Chapter II, Theorem 2.4(b), p. 52: the map `(x : y : z) ↦ (u² x + r z : u³ y + s u² x + t z : z)` between the curves of the two equations; the identity follows by expansion, over any commutative ring (the field hypothesis of the source is not used).
