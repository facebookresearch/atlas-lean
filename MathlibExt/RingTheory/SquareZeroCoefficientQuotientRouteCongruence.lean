/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SquareZeroCongruentRingCoefficientDifference

/-!
# Original coefficient routes congruent modulo an ideal give equal quotient-unit observations

Native quotient representatives preserve the original route
congruence. The quotient-unit map and the actual target ideal
action agree even when original ring coefficient routes differ.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uS

namespace MathlibExt.UnitExtensionCoefficients

open MathlibExt.SquareZeroBoundary

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]

/-- **Original congruent ring routes induce the same actual quotient ring map.**
Fix arbitrary original coefficient routes \(u,v:R\to S\), actual
two-sided ideals \(I,J\), and the displayed original inclusions and
congruence modulo \(J\). Quotient and unit maps are native ideal constructions.

For original \(u,v\) with differences in \(J\), the actual native
maps \(R/I\to S/J\) agree on every original representative.
Both original ideal inclusions and the route congruence are retained.

Source: derived here.
-/
theorem quotientRingCoefficient_congruent_routes (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (u v : R →+* S)
    (hu : I ≤ J.comap u) (hv : I ≤ J.comap v) (h : ∀ r : R, u r - v r ∈ J) :
    Ideal.quotientMap J u hu = Ideal.quotientMap J v hv := by
  apply RingHom.ext
  intro q
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  have hd := Ideal.Quotient.eq_zero_iff_mem.mpr (h r)
  rw [map_sub, sub_eq_zero] at hd
  exact hd

/-- **The actual quotient-unit routes agree on original unit representatives.**
Fix arbitrary original coefficient routes \(u,v:R\to S\), actual
two-sided ideals \(I,J\), and the displayed original inclusions and
congruence modulo \(J\). Quotient and unit maps are native ideal constructions.

The original route congruence gives equality of the native
quotient-unit coefficient maps, retaining their actual values and inverses.

Source: derived here.
-/
theorem quotientUnitCoefficient_congruent_routes (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (u v : R →+* S)
    (hu : I ≤ J.comap u) (hv : I ≤ J.comap v) (h : ∀ r : R, u r - v r ∈ J) :
    quotientUnitCoefficientMap I J u hu = quotientUnitCoefficientMap I J v hv := by
  unfold quotientUnitCoefficientMap
  rw [quotientRingCoefficient_congruent_routes I J u v hu hv h]

/-- **Congruent original routes give the same actual target quotient-unit ideal action.**
Fix arbitrary original coefficient routes \(u,v:R\to S\), actual
two-sided ideals \(I,J\), and the displayed original inclusions and
congruence modulo \(J\). Quotient and unit maps are native ideal constructions.

For zero original products in \(J\), the same original source quotient
unit \(q\) acts identically through either native coefficient route on each actual \(a\in J\).
No original ring-route equality or expected-action premise is assumed.

Source: derived here.
-/
theorem quotientUnitIdealAction_congruent_routes (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (u v : R →+* S)
    (hu : I ≤ J.comap u) (hv : I ≤ J.comap v) (h : ∀ r : R, u r - v r ∈ J)
    (hJ : ∀ a : S, a ∈ J → ∀ b : S, b ∈ J → a * b = 0)
    (q : (R ⧸ I)ˣ) (a : J) :
    quotientUnitIdealAction J hJ (quotientUnitCoefficientMap I J u hu q) a =
      quotientUnitIdealAction J hJ (quotientUnitCoefficientMap I J v hv q) a := by
  rw [quotientUnitCoefficient_congruent_routes I J u v hu hv h]

end MathlibExt.UnitExtensionCoefficients
