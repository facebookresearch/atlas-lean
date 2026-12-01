/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProperGlobalSections
public import MathlibExt.AlgebraicGeometry.EllipticCurve.ProjectiveSchemeIntegral
public import MathlibExt.AlgebraicGeometry.EllipticCurve.ProjectiveSchemeChartAtInfinity

/-!
# Global functions on the projective scheme of a Weierstrass curve over a field

For a Weierstrass curve `W` over a field `K`, the structure map `K → Γ(W.ProjectiveScheme, O)` is an
isomorphism: the projective scheme is integral and universally closed (for example proper) over
`K`, with the `K`-rational point `[0 : 1 : 0]`
(`AlgebraicGeometry.isIso_appTop_of_isIntegral_of_universallyClosed`). For an elliptic curve `E`
over `K`, this is `H⁰(E, O_E) = K`.

## Main results

* `WeierstrassCurve.isIso_appTop_projectiveSchemeToSpec`: for a Weierstrass curve over a field,
  the structure map from the field to the global functions of its projective scheme is an
  isomorphism.

## References

* B. Conrad, *Minimal models for elliptic curves* (21 November 2015), proof of Theorem 2.6, p. 3.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace WeierstrassCurve

/-- **Global functions on a Weierstrass curve over a field.** For a Weierstrass curve `W` over a
field `K`, the structure map `K → Γ(W.ProjectiveScheme, O)` is an isomorphism. For an elliptic
curve `E` over `K` this is `H⁰(E, O_E) = K`, as used in the proof of Theorem 2.6 of B. Conrad,
*Minimal models for elliptic curves* (21 November 2015), p. 3. -/
theorem isIso_appTop_projectiveSchemeToSpec {K : Type u} [Field K] (W : WeierstrassCurve K) :
    IsIso ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ W.projectiveSchemeToSpec.appTop) :=
  isIso_appTop_of_isIntegral_of_universallyClosed W.projectiveSchemeToSpec W.zeroSection
    W.zeroSection_projectiveSchemeToSpec

end WeierstrassCurve
