/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.LinearAlgebra.Quotient.Defs
public import MathlibExt.Analysis.SpecialFunctions.Elliptic.WeierstrassCurveUniformizationMetric

namespace MathlibExt.Analysis.WeierstrassParametrizationGroupIsomorphismWanted

open scoped PeriodPair

open Classical in
/-- **The Weierstrass parametrization is a group isomorphism.** For a period pair `L` with
lattice `Λ = ℤ ω₁ + ℤ ω₂`, the curve `E_L : y² = x³ - (g₂/4) x - g₃/4` is elliptic.
There is a map `Φ : ℂ → E_L(ℂ)` sending `z ∉ Λ` to `(℘(z), ℘'(z)/2)` and `z ∈ Λ`
to the point at infinity `O`. For every `z, w : ℂ`, `Φ(z + w) = Φ(z) + Φ(w)` under
the standard chord-and-tangent group law. There is an additive equivalence
`e : ℂ / Λ ≃+ E_L(ℂ)` with `e([z]) = Φ(z)` for every `z : ℂ`.
Here `E_L(ℂ)` is Mathlib's group of nonsingular affine points together with `O`;
ellipticity ensures that every affine point on the curve is nonsingular.

Sources: J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106,
Springer, 2009, Proposition VI.3.6, with the coordinate normalization `y = Y/2`;
NIST Digital Library of Mathematical Functions, §23.10, equation 23.10.1
(https://dlmf.nist.gov/23.10). -/
theorem_wanted weierstrass_parametrization_group_isomorphism (L : PeriodPair) :
    let E : WeierstrassCurve ℂ := L.weierstrassCurve
    E.IsElliptic ∧
      ∃ Φ : ℂ → E.toAffine.Point,
        (∀ z : ℂ, z ∈ L.lattice → Φ z = 0) ∧
        (∀ z : ℂ, z ∉ L.lattice →
          ∃ h : E.toAffine.Nonsingular (℘[L] z) (℘'[L] z / 2),
            Φ z = WeierstrassCurve.Affine.Point.some (℘[L] z) (℘'[L] z / 2) h) ∧
        (∀ z w : ℂ, Φ (z + w) = Φ z + Φ w) ∧
        ∃ e : (ℂ ⧸ L.lattice) ≃+ E.toAffine.Point,
          ∀ z : ℂ, e (Submodule.Quotient.mk z) = Φ z

end MathlibExt.Analysis.WeierstrassParametrizationGroupIsomorphismWanted
