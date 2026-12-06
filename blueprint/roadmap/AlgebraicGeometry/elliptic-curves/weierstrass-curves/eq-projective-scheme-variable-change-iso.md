# A morphism that is a variable change on the affine chart is that variable change

Let `W`
be a Weierstrass curve over a field `F` and `C = (u, r, s, t)` a variable change, and let
`φ : (C • W).ProjectiveScheme ⟶ W.ProjectiveScheme` be a morphism over `Spec F` whose restriction
to the affine chart `Spec A_{C • W}` is `Spec` of the affine variable change
`x ↦ u² x' + r`, `y ↦ u³ y' + u² s x' + t` (`WeierstrassCurve.affineVariableChange`). Then `φ` is
the isomorphism `(x : y : z) ↦ (u² x + r z : u³ y + s u² x + t z : z)`
(`WeierstrassCurve.projectiveSchemeVariableChangeIso`). The discriminant is not used.

## Sources

- J. S. Milne, *Elliptic Curves*, 2nd ed., author's version <https://jmilne.org/math/Books/EC2.pdf>, Chapter II, Theorem 2.4(b), p. 52 (the form of the isomorphism), and the proof of Theorem 2.1(b), pp. 50–51 (two maps agreeing on the affine part).
