/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Trichromatic linear model of color matching

A light is a nonnegative spectral density, modulo equality almost everywhere.

## i. Overview

Three nonnegative, linearly independent essentially bounded sensitivities on a compact real
wavelength interval define a response by integration against each sensitivity. The pairing
extends to a continuous linear map on signed integrable spectra.

## ii. Key results

* `TrichromaticModel.lo_lt_hi` shows that a model needs an interval of positive length.
* `TrichromaticModel.response_apply` gives the three component integrals.
* `TrichromaticModel.response_nonneg` gives nonnegativity for lights.
* `TrichromaticModel.matches_add` and `TrichromaticModel.matches_scale` give the matching laws.

## iii. Table of contents

* A. Spectra, responses and chromaticity.

## iv. References

R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I,
New Millennium Edition (2010), [§§35–3 and 35–4](https://www.feynmanlectures.caltech.edu/I_35.html).
The Lebesgue-space formulation below is derived here for the linear model.
-/

@[expose] public section

set_option autoImplicit false

namespace PhyslibExt.Physics.Colorimetry

open MeasureTheory
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- The three cone sensitivity functions on `[lo, hi]`, taken up to equality almost everywhere
for restricted Lebesgue measure. Nonnegativity and linear independence refer to these classes.
Linear independence forces `lo < hi` (`TrichromaticModel.lo_lt_hi`): for `hi ≤ lo` the interval
is Lebesgue-null and there is no model. -/
structure TrichromaticModel (lo hi : ℝ) where
  /-- The three sensitivity functions (long, medium, short wavelength). -/
  sensitivity : Fin 3 → Lp ℝ ∞ (volume.restrict (Set.Icc lo hi))
  /-- Each sensitivity is nonnegative almost everywhere on the wavelength interval. -/
  sensitivity_nonneg : ∀ i, ∀ᵐ x ∂(volume.restrict (Set.Icc lo hi)), 0 ≤ sensitivity i x
  /-- The three sensitivity classes are linearly independent over the reals. -/
  sensitivity_independent : LinearIndependent ℝ sensitivity

/-- A light on `[lo, hi]` is an integrable real spectrum that is nonnegative almost everywhere. -/
abbrev Light (lo hi : ℝ) :=
  {I : Lp ℝ 1 (volume.restrict (Set.Icc lo hi)) //
    ∀ᵐ x ∂(volume.restrict (Set.Icc lo hi)), 0 ≤ I x}

variable {lo hi : ℝ}

namespace Light

/-- Add two lights by adding their spectra. -/
def add (I J : Light lo hi) : Light lo hi :=
  ⟨I.val + J.val, by
    filter_upwards [Lp.coeFn_add I.val J.val, I.property, J.property] with x hx hI hJ
    rw [hx]
    exact add_nonneg hI hJ⟩

/-- Multiply the spectrum of a light by a nonnegative real scalar. -/
def scale (I : Light lo hi) (c : ℝ≥0) : Light lo hi :=
  ⟨(c : ℝ) • I.val, by
    filter_upwards [Lp.coeFn_smul (c : ℝ) I.val, I.property] with x hx hI
    rw [hx]
    exact mul_nonneg c.coe_nonneg hI⟩

end Light

namespace TrichromaticModel

/-! ## A. Spectra, responses and chromaticity -/

/-- A model needs a wavelength interval of positive length: for `hi ≤ lo` the interval is
Lebesgue-null, every sensitivity class vanishes, and three vanishing classes are not linearly
independent (derived here). -/
lemma lo_lt_hi (M : TrichromaticModel lo hi) : lo < hi := by
  by_contra h
  have hμ : volume.restrict (Set.Icc lo hi) = 0 := by
    rw [Measure.restrict_eq_zero, Real.volume_Icc, ENNReal.ofReal_eq_zero]
    linarith [not_lt.mp h]
  have h0 : M.sensitivity 0 = 0 := by
    apply Lp.ext
    rw [Filter.EventuallyEq, ae_eq_bot.2 hμ]
    exact Filter.eventually_bot
  exact M.sensitivity_independent.ne_zero 0 h0

/-- **Trichromatic linear model of color matching.** The signed response `r(I)` is the continuous
linear map from `L¹` to `ℝ³` obtained by integrating the product of `I` and each of the three
`L∞` sensitivities over `[lo, hi]`. Hölder pairing uses equivalence classes modulo almost-everywhere
equality. On a `Light` the same map is the nonnegative-spectrum response.

Feynman, Leighton and Sands, *The Feynman Lectures on Physics*, Vol. I,
[§35–3, Eqs. (35.2)–(35.6)](https://www.feynmanlectures.caltech.edu/I_35.html#Ch35-S3),
for matching and the vector law. The `L¹`–`L∞` implementation is derived here. -/
noncomputable def response (M : TrichromaticModel lo hi) :
    Lp ℝ 1 (volume.restrict (Set.Icc lo hi)) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict (Set.Icc lo hi)) 1 ∞).flip
      (M.sensitivity i)

/-- The `i`th coordinate is the integral of the spectrum times the corresponding sensitivity. -/
lemma response_apply (M : TrichromaticModel lo hi)
    (I : Lp ℝ 1 (volume.restrict (Set.Icc lo hi))) (i : Fin 3) :
    M.response I i = ∫ x in Set.Icc lo hi, I x * M.sensitivity i x := by
  exact (ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral I (M.sensitivity i)

/-- A light has a nonnegative response in every coordinate; derived here by integral positivity. -/
lemma response_nonneg (M : TrichromaticModel lo hi) (I : Light lo hi) (i : Fin 3) :
    0 ≤ M.response I.val i := by
  rw [response_apply]
  apply integral_nonneg_of_ae
  filter_upwards [I.property, M.sensitivity_nonneg i] with x hI hM
  exact mul_nonneg hI hM

/-- Two lights match when the three components of their responses agree. -/
def Matches (M : TrichromaticModel lo hi) (I J : Light lo hi) : Prop :=
  M.response I.val = M.response J.val

/-- A match is preserved by adding a common light (Feynman et al., §35–3, Eq. (35.3)). -/
lemma matches_add (M : TrichromaticModel lo hi) {I J : Light lo hi} (h : M.Matches I J)
    (K : Light lo hi) : M.Matches (I.add K) (J.add K) := by
  change M.response I.val = M.response J.val at h
  simp only [Matches, Light.add, map_add, h]

/-- A match is preserved by common nonnegative rescaling. H. Grassmann, *Zur Theorie der
Farbenmischung*, Annalen der Physik 165 (1853) 69–84,
[doi:10.1002/andp.18531650505](https://doi.org/10.1002/andp.18531650505), as reported by
R. Kuehni, [*Color mixture*](http://www.scholarpedia.org/article/Color_mixture), Scholarpedia
6(1):10686 (2011), § "Conventional mixture of light", records proportionality for positive
scales. The case `c = 0` is derived here. -/
lemma matches_scale (M : TrichromaticModel lo hi) {I J : Light lo hi} (h : M.Matches I J)
    (c : ℝ≥0) : M.Matches (I.scale c) (J.scale c) := by
  change M.response I.val = M.response J.val at h
  simp only [Matches, Light.scale, map_smul, h]

/-- Chromaticity divides the response by its component sum, leaving the zero response undefined.
Feynman et al., §35–4, describes the projection after common intensity normalization. -/
noncomputable def chromaticity (M : TrichromaticModel lo hi) (I : Light lo hi) :
    Option (Fin 3 → ℝ) := by
  classical
  exact if M.response I.val = 0 then none
    else some fun i => M.response I.val i / ∑ j, M.response I.val j

end TrichromaticModel

end

end PhyslibExt.Physics.Colorimetry
