# An isomorphism fixing `O` that is a variable change on the affine chart

Let `W` be a
Weierstrass curve over a field `F`, `C` a variable change, and `φ : (C • W).ProjectiveScheme ⟶
W.ProjectiveScheme` an isomorphism over `Spec F` carrying `O` to `O`. If the `F`-algebra
isomorphism `A_W ≃ₐ[F] A_{C • W}`, `f ↦ f ∘ φ`, by which `φ` acts on the affine charts
(`WeierstrassCurve.affineChartAlgEquiv`) is the affine variable change of `C`, then `φ` is the
isomorphism `(x : y : z) ↦ (u² x + r z : u³ y + s u² x + t z : z)`.

## Sources

- J. S. Milne, *Elliptic Curves*, 2nd ed., author's version <https://jmilne.org/math/Books/EC2.pdf>, Chapter II, Theorem 2.4(b), p. 52, and the proof of Theorem 2.1(b), pp. 50–51.
