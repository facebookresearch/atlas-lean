/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-! # Binned glacier hypsometry -/

namespace WantedExt.EarthScience

open MeasureTheory
open scoped BigOperators

/-- Binned hypsometry of a dated glacier's horizontal footprint. The finite family `band`
is a measurable, disjoint cover of `footprint date`; each part lies within the footprint
and between the contour elevations `lower i ≤ upper i`, including either contour level.
The supplied disjoint partition determines membership at contour levels, including flat
regions of positive area. Map areas are Lebesgue areas in the horizontal plane, rather
than areas of the sloping glacier surface. Each occupied (nonempty) band is explicitly
assumed to have positive map area, and the footprint has finite area. These conditions
exclude nonempty bands of zero area and make real-valued areas well defined.

There are band areas `area`, total map area `total`, and band fractions `weight` such that
each band area is its horizontal Lebesgue area and each occupied band has positive area,
the total is both the footprint's area and the sum of band areas, and each fraction is
`area i / total`. For a nonempty footprint the total is positive and the fractions sum to
one. No stake observations occur in the hypotheses or area assignment; in particular,
the definition applies when there are no stakes in any positive-area band.

Sources: J. G. Cogley et al., *Glossary of Glacier Mass Balance and Related Terms* (2011),
“Area-altitude distribution”, p. 25, and “Hypsometry”, p. 51; D. H. Elsberg et al.,
*Quantifying the effects of climate and surface change on glacier mass balance*,
section “Definition of the conventional and reference-surface glacier-wide balance rates”,
equations (2)–(5), for the map-plane projection and area distributions. -/
public theorem_wanted binned_glacier_hypsometry
    {Date : Type*} (date : Date)
    (footprint : Date → Set (ℝ × ℝ)) (elevation : Date → (ℝ × ℝ) → ℝ)
    (n : ℕ) (lower upper : Fin n → ℝ) (band : Fin n → Set (ℝ × ℝ))
    (hinterval : ∀ i, lower i ≤ upper i)
    (hband : ∀ i, band i ⊆
      footprint date ∩ (elevation date) ⁻¹' Set.Icc (lower i) (upper i))
    (hmeasurable : ∀ i, MeasurableSet (band i))
    (hdisjoint : Pairwise (fun i j => Disjoint (band i) (band j)))
    (hcover : (⋃ i, band i) = footprint date)
    (hfinite : volume (footprint date) ≠ ⊤)
    (hpositive : ∀ i, (band i).Nonempty → 0 < volume.real (band i)) :
    ∃ (area : Fin n → ℝ) (total : ℝ) (weight : Fin n → ℝ),
      (∀ i, area i = volume.real (band i)) ∧
      (∀ i, (band i).Nonempty → 0 < area i) ∧
      total = volume.real (footprint date) ∧
      total = ∑ i, area i ∧
      ((footprint date).Nonempty → 0 < total ∧ ∑ i, weight i = 1) ∧
      ∀ i, weight i = area i / total

end WantedExt.EarthScience
