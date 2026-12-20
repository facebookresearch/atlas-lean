# Planar integral Weierstrass model

**Planar integral Weierstrass model** (B. Conrad, *Minimal models for elliptic curves*,
Definition 2.1, p. 2). Let `R` be a discrete valuation ring with fraction field `K`, and let `E`
be an elliptic curve over `K`, presented by a Weierstrass equation. A planar integral Weierstrass
model of `E` over `R` consists of

* a Weierstrass curve `W` over `R`, i.e. coefficients `a₁, a₂, a₃, a₄, a₆ ∈ R` of the equation
  `y² + (a₁ x + a₃) y = x³ + a₂ x² + a₄ x + a₆`; its scheme `W.ProjectiveScheme` is the closed
  subscheme of the projective plane over `R` cut out by the homogenized equation;
* an isomorphism `i : W_K ≅ E` of `K`-schemes, where `W_K` is the generic fibre, the pullback of
  `W.ProjectiveScheme → Spec R` along `Spec K → Spec R`, and `E` is `E.ProjectiveScheme`,
  carrying the point `[0 : 1 : 0]` of `W_K` (the base change of `W.zeroSection`) to the identity
  `E.zeroSection`.

No condition on the discriminant of `W` is imposed; the source imposes none either.

On the presentation of `E`: the source's elliptic curve over `K` is an abstract one (a smooth
proper geometrically connected curve of genus `1` with a rational point). Here `E` is given by a
Weierstrass equation with invertible discriminant, whose scheme `E.ProjectiveScheme` with the
section `E.zeroSection` is such a curve. Every elliptic curve over `K` is isomorphic to one of this
form (Riemann–Roch), so this is a choice of presentation of the input, not a restriction up to
isomorphism.
