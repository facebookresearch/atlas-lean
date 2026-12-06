/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.RingTheory.FormalGroup.CoordinateChange

@[expose] public section

namespace FormalGroup

/-- A power series over a commutative ring is a strict isomorphism from `F` to `G`
exactly when it has the form `f(T) = T + b₁ T² + b₂ T³ + ⋯` and satisfies
`f(F(X, Y)) = G(f(X), f(Y))`. Its compositional inverse exists over the same ring
and also has zero constant coefficient and linear coefficient one, preserving
the chosen linear normalization. The coefficients of degree at least two are
unrestricted. In a graded setting they have the degrees making the series
homogeneous; for a complex orientation, replacing `x` by `f(x)` gives this
coordinate-change identity.

Sources: D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*,
Appendix 2, §1 (https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf);
N. P. Strickland, *Formal Schemes and Formal Groups*, §6
(https://arxiv.org/abs/math/0011121). -/
theorem_wanted exists_strict_lawIso_series_eq_iff
    {R : Type*} [CommRing R] (F G : FormalGroup R) (f : PowerSeries R) :
    (∃ φ : LawIso F G, φ.series = f ∧ PowerSeries.coeff 1 φ.series = 1 ∧
      ∃ g : PowerSeries R, PowerSeries.constantCoeff g = 0 ∧
        PowerSeries.coeff 1 g = 1 ∧ PowerSeries.subst f g = PowerSeries.X ∧
        PowerSeries.subst g f = PowerSeries.X) ↔
      PowerSeries.constantCoeff f = 0 ∧ PowerSeries.coeff 1 f = 1 ∧
        PowerSeries.subst F.toPowerSeries f =
          MvPowerSeries.subst ![LawHom.substX 0 f, LawHom.substX 1 f] G.toPowerSeries

end FormalGroup
