/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Definitions/Def_AlgebraicCurve_RatFuncPlaceClassification.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The classification of the places of degree one,
`AlgebraicCurve.RationalFunctionField.eq_placeOfPoint_or_eq_placeInfty_of_deg_eq_one`, follows
`AlgebraicCurve.RationalFunctionField.exists_eq_placeOfPoint` in
`MathlibExt/AlgebraicGeometry/Curve/RatFuncPlaceClassification.lean`, which carries the same
notice, with a degree-one place in place of an algebraically closed field.
-/

module

public import MathlibExt.AlgebraicGeometry.Curve.RatFuncPlaceClassification
import MathlibExt.AlgebraicGeometry.Curve.RatFuncPlaceInftyDeg

/-!
# The places of degree one of $K(x)$

For a finite field $K$ with $q$ elements, the rational function field $K(x)$ has exactly $q + 1$
places of degree one (`AlgebraicCurve.RationalFunctionField.ncard_places_deg_eq_one`). Over any
field, the places of degree one are the zeros of $x - a$ for $a \in K$ and the place at infinity
(`AlgebraicCurve.RationalFunctionField.eq_placeOfPoint_or_eq_placeInfty_of_deg_eq_one`).
-/

set_option autoImplicit false

@[expose] public section

open Polynomial IsDedekindDomain

namespace AlgebraicCurve.RationalFunctionField

variable {K : Type*} [Field K]

/-- **The places of degree one of $K(x)$.** Over any field $K$, a place of the rational function
field $K(x)$ of degree one is the zero of $x - a$ for some $a \in K$
(`AlgebraicCurve.RationalFunctionField.placeOfPoint`) or the place at infinity
(`AlgebraicCurve.RationalFunctionField.placeInfty`).

The proof: a finite place, at a prime $(p)$ of $K[x]$, has degree `natDegree p`
(`AlgebraicCurve.RationalFunctionField.deg_ofHeightOneSpectrum`), so $p$ has degree one and a root.

Source: H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in
Mathematics 254, Springer, 2009, Section 1.2 ("The Rational Function Field"). -/
theorem eq_placeOfPoint_or_eq_placeInfty_of_deg_eq_one [DecidableEq (RatFunc K)]
    {v : Place K (RatFunc K)} (hv : v.deg = 1) :
    (∃ a : K, v = placeOfPoint K a) ∨ v = placeInfty K := by
  rcases eq_ofHeightOneSpectrum_or_eq_placeInfty v with ⟨w, rfl⟩ | h
  · obtain ⟨p, hp, hwp⟩ := exists_irreducible_span K w
    rw [deg_ofHeightOneSpectrum K hwp] at hv
    obtain ⟨a, ha⟩ := exists_root_of_degree_eq_one ((degree_eq_iff_natDegree_eq hp.ne_zero).2 hv)
    have hassoc : Associated ((X : K[X]) - C a) p :=
      (irreducible_X_sub_C a).associated_of_dvd hp (dvd_iff_isRoot.mpr ha)
    refine Or.inl ⟨a, congrArg Place.ofHeightOneSpectrum (HeightOneSpectrum.ext ?_)⟩
    rw [hwp, heightOneSpectrumOfIrreducible_asIdeal]
    exact (Ideal.span_singleton_eq_span_singleton.mpr hassoc).symm
  · exact Or.inr h

/-- **The rational places of $\mathbb{F}_q(x)$.** For a finite field $K$ with $q$ elements, the
rational function field $K(x)$ has exactly $q + 1$ places of degree one.

The declaration gives only this count. Its proof identifies the places as the zero of $x - a$ for
each $a \in K$ (`AlgebraicCurve.RationalFunctionField.placeOfPoint`) and the place at infinity
(`AlgebraicCurve.RationalFunctionField.placeInfty`), but the theorem states neither this
classification nor the correspondence with the points of the projective line.

This is the standard description of the places of $K(x)$: H. Stichtenoth, *Algebraic Function
Fields and Codes*, 2nd ed., Graduate Texts in Mathematics 254, Springer, 2009, Section 1.2 ("The
Rational Function Field"). -/
theorem ncard_places_deg_eq_one [Finite K] :
    {v : Place K (RatFunc K) | v.deg = 1}.ncard = Nat.card K + 1 := by
  classical
  have := Fintype.ofFinite K
  have hrange : Set.range (ofOption K) = {v | v.deg = 1} := by
    ext v
    refine ⟨?_, fun hv => ?_⟩
    · rintro ⟨_ | a, rfl⟩
      · exact deg_placeInfty K
      · exact deg_placeOfPoint K a
    · rcases eq_placeOfPoint_or_eq_placeInfty_of_deg_eq_one hv with ⟨a, rfl⟩ | rfl
      · exact ⟨some a, rfl⟩
      · exact ⟨none, rfl⟩
  rw [← hrange, Set.ncard_range_of_injective (ofOption_injective K), Nat.card_eq_fintype_card,
    Fintype.card_option, Nat.card_eq_fintype_card]

end AlgebraicCurve.RationalFunctionField
