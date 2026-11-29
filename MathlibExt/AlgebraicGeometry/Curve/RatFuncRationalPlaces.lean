/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Curve.RatFuncPlaceClassification
import MathlibExt.AlgebraicGeometry.Curve.RatFuncPlaceInftyDeg

/-!
# The places of degree one of $K(x)$

The places of degree one of the rational function field $K(x)$ are the zeros of $x - a$ for
$a \in K$ and the place at infinity. So for a finite field $K$ with $q$ elements there are
exactly $q + 1$ of them (`AlgebraicCurve.RationalFunctionField.card_places_deg_eq_one`).
-/

set_option autoImplicit false

@[expose] public section

open Polynomial IsDedekindDomain

namespace AlgebraicCurve.RationalFunctionField

variable {K : Type*} [Field K]

-- A place of degree one is the zero of some `x - a` or the place at infinity: a finite place
-- `Place.ofHeightOneSpectrum w` with `w = (p)` has degree `natDegree p`, so `p` has a root.
private theorem eq_placeOfPoint_or_eq_placeInfty_of_deg_eq_one [DecidableEq (RatFunc K)]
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
rational function field $K(x)$ has exactly $q + 1$ places of degree one: the zero of $x - a$ for
each $a \in K$ (`AlgebraicCurve.RationalFunctionField.placeOfPoint`) and the place at infinity
(`AlgebraicCurve.RationalFunctionField.placeInfty`). Equivalently, the projective line over
$\mathbb{F}_q$ has $q + 1$ rational points.

This is the standard description of the places of $K(x)$: H. Stichtenoth, *Algebraic Function
Fields and Codes*, 2nd ed., Graduate Texts in Mathematics 254, Springer, 2009, Section 1.2 ("The
Rational Function Field"). -/
theorem card_places_deg_eq_one [Fintype K] :
    {v : Place K (RatFunc K) | v.deg = 1}.ncard = Fintype.card K + 1 := by
  classical
  have hinj : Function.Injective (ofOption K) := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact absurd h.symm (placeOfPoint_ne_placeInfty K b)
    · exact absurd h (placeOfPoint_ne_placeInfty K a)
    · exact congrArg some (placeOfPoint_injective K h)
  have hrange : Set.range (ofOption K) = {v | v.deg = 1} := by
    ext v
    refine ⟨?_, fun hv => ?_⟩
    · rintro ⟨_ | a, rfl⟩
      · exact deg_placeInfty K
      · exact deg_placeOfPoint K a
    · rcases eq_placeOfPoint_or_eq_placeInfty_of_deg_eq_one hv with ⟨a, rfl⟩ | rfl
      · exact ⟨some a, rfl⟩
      · exact ⟨none, rfl⟩
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_option]

end AlgebraicCurve.RationalFunctionField
