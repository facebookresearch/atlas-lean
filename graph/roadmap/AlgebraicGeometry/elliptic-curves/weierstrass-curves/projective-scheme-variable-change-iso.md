# The isomorphism of projective Weierstrass curves given by a variable change

Let `W` be
a Weierstrass curve over a commutative ring `R` and `C = (u, r, s, t)` a variable change. This is
the isomorphism of schemes `Proj S_{C • W} ≅ Proj S_W` whose morphism is
`AlgebraicGeometry.Proj.map` of the graded ring map `S_W → S_{C • W}`,
`X ↦ u² X + r Z`, `Y ↦ u³ Y + u² s X + t Z`, `Z ↦ Z`
(`WeierstrassCurve.projectiveGradedVariableChange`), and whose inverse is `Proj.map` of the map
induced by `C⁻¹`; on points it is `(x : y : z) ↦ (u² x + r z : u³ y + s u² x + t z : z)`. It
lies over `Spec R` (`projectiveSchemeVariableChangeIso_hom_projectiveSchemeToSpec`), matches the
zero sections (`zeroSection_comp_projectiveSchemeVariableChangeIso_hom`) and restricts on the
affine charts to the affine variable change
(`affineChart_comp_projectiveSchemeVariableChangeIso_hom`).

## Sources

- J. S. Milne, *Elliptic Curves*, 2nd ed., author's version <https://jmilne.org/math/Books/EC2.pdf>, Chapter II, Theorem 2.4(b), p. 52 (the map, there over a field for curves with nonzero discriminant; neither hypothesis is used here). The converse part of the source (every isomorphism fixing `O` has this form) is not proved here.
