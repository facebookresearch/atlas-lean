/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Curve.OrdEqNegLog
public import MathlibExt.AlgebraicGeometry.Curve.DivisorClassGroup
public import MathlibExt.RingTheory.ClassGroup.FiniteIdeleContent

/-!
# The order at a height-one prime is the exponent in the principal ideal

For a Dedekind domain `R` with fraction field `F` and a height-one prime `w`, the order of `f ≠ 0`
at the place of `w` is the exponent of `w` in the principal fractional ideal `(f)`
(`AlgebraicCurve.Place.ord_ofHeightOneSpectrum_eq_count`).
-/

@[expose] public section

namespace AlgebraicCurve.Place

open IsDedekindDomain

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {R : Type*} [CommRing R]
  [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F] [Algebra K R] [IsScalarTower K R F]

/-- Let `K` be a field, `R` a Dedekind domain that is a `K`-algebra, `F` the fraction field of `R`,
with compatible `K`-algebra structure, and `w` a height-one prime of `R`. For `f ≠ 0` in `F`, the
order of `f` at the place `AlgebraicCurve.Place.ofHeightOneSpectrum w` is `-log` of the `w`-adic
valuation of `f`. This generalizes
`AlgebraicCurve.RationalFunctionField.ord_ofHeightOneSpectrum_eq_neg_log` from `K[X]` to any such
Dedekind domain. -/
theorem ord_ofHeightOneSpectrum_eq_neg_log (w : HeightOneSpectrum R) {f : F} (hf : f ≠ 0) :
    (ofHeightOneSpectrum (K := K) w).ord f = -((w.valuation F) f).log := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer F
  exact ord_eq_neg_log_of_valuationSubring_eq _ (w.valuation F)
    (ofHeightOneSpectrum_toValuationSubring w).symm hπ hf

/-- **The order of a function at a prime is its exponent in the principal ideal.** Let `K` be a
field, `R` a Dedekind domain that is a `K`-algebra, `F` the fraction field of `R`, with compatible
`K`-algebra structure, `w` a height-one prime of `R`, and `f ≠ 0` in `F`. The order of `f` at the
place `AlgebraicCurve.Place.ofHeightOneSpectrum w` is the exponent of `w` in the principal
fractional ideal `(f)`: both are `-log` of the `w`-adic valuation of `f` (the first by
`AlgebraicCurve.Place.ord_ofHeightOneSpectrum_eq_neg_log`, the second by
`IsDedekindDomain.FiniteAdeleRing.count_spanSingleton_eq_neg_log_valuation`). -/
theorem ord_ofHeightOneSpectrum_eq_count (w : HeightOneSpectrum R) {f : F} (hf : f ≠ 0) :
    (ofHeightOneSpectrum (K := K) w).ord f =
      FractionalIdeal.count F w (FractionalIdeal.spanSingleton (nonZeroDivisors R) f) := by
  rw [ord_ofHeightOneSpectrum_eq_neg_log w hf]
  exact (FiniteAdeleRing.count_spanSingleton_eq_neg_log_valuation R F w (Units.mk0 f hf)).symm

end AlgebraicCurve.Place
