/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.ProjectiveSchemeBaseChange
public import MathlibExt.AlgebraicGeometry.EllipticCurve.WeierstrassModel

/-!
# The planar Weierstrass model of an integral Weierstrass equation

Let `R` be a discrete valuation ring with fraction field `K` and let `W` be a Weierstrass curve
over `R` whose base change `W_K` to `K` is elliptic. The projective curve of `W`, with the
identification of its generic fibre with the projective curve of `W_K`
(`WeierstrassCurve.baseChangeIso`), is a planar integral Weierstrass model of `W_K`
(`WeierstrassCurve.PlanarWeierstrassModel.ofBaseChange`).

## References

* B. Conrad, "Minimal models for elliptic curves", notes (version of 21 November 2015),
  <http://math.stanford.edu/~conrad/papers/minimalmodel.pdf>, Definition 2.1, p. 2.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type u} [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- **The planar model of an integral Weierstrass equation.** Let `R` be a discrete valuation
ring with fraction field `K` and `W` a Weierstrass curve over `R` whose base change `W_K` is
elliptic. Then `W`, with the isomorphism from the generic fibre of its projective curve to the
projective curve of `W_K` (the inverse of `WeierstrassCurve.baseChangeIso`), is a planar integral
Weierstrass model of `W_K` over `R`: the isomorphism is over `Spec K` and carries the base change
of `[0 : 1 : 0]` to the identity `[0 : 1 : 0]` of `W_K`.

Source: B. Conrad, "Minimal models for elliptic curves", notes (version of 21 November 2015),
<http://math.stanford.edu/~conrad/papers/minimalmodel.pdf>, Definition 2.1, p. 2. -/
noncomputable def PlanarWeierstrassModel.ofBaseChange (W : WeierstrassCurve R)
    [(W.baseChange K).IsElliptic] : (W.baseChange K).PlanarWeierstrassModel R where
  W := W
  i := (W.baseChangeIso K).symm
  i_hom_projectiveSchemeToSpec := by
    rw [Iso.symm_hom, Iso.inv_comp_eq, baseChangeIso_hom_snd]
  zeroSection_i_hom := by
    rw [Iso.symm_hom, Iso.comp_inv_eq, zeroSection_baseChangeIso_hom]

/-- The Weierstrass curve of the planar model `PlanarWeierstrassModel.ofBaseChange W` is `W`. -/
@[simp]
theorem PlanarWeierstrassModel.ofBaseChange_W (W : WeierstrassCurve R)
    [(W.baseChange K).IsElliptic] : (PlanarWeierstrassModel.ofBaseChange (K := K) W).W = W :=
  rfl

end WeierstrassCurve
