/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.MeasureTheory.Measure.CompleteLattice

/-!
# The common part of two measures and their variation distance

A Hahn separator realizes the infimum of two measures by selecting the smaller restriction
on each of the two sides. Its common mass accounts for the precise deficit from maximal
variation distance.
-/

public section

open Set MeasureTheory

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}

/-- **The common part of two measures along a Hahn separator.**
Suppose $H$ is measurable, $\mu$ is dominated by $\nu$ on $H$, and $\nu$ is dominated by
$\mu$ on its complement. The greatest measure dominated by both $\mu$ and $\nu$ is
$\mu|_H+\nu|_{H^c}$. Domination here means comparison on every measurable subset.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9B, 9.23, p. 267,
and Exercise 5, p. 278, https://measure.axler.net/; the common-part identity for any pair
admitting such a separator is derived here. -/
theorem IsHahnDecomposition.inf_eq_restrict_add {H : Set X} (h : IsHahnDecomposition μ ν H) :
    μ ⊓ ν = μ.restrict H + ν.restrict Hᶜ := by
  apply le_antisymm
  · calc
      μ ⊓ ν = (μ ⊓ ν).restrict H + (μ ⊓ ν).restrict Hᶜ :=
        (Measure.restrict_add_restrict_compl h.measurableSet).symm
      _ ≤ _ := add_le_add (Measure.restrict_mono subset_rfl inf_le_left)
        (Measure.restrict_mono subset_rfl inf_le_right)
  · apply le_inf
    · exact (add_le_add le_rfl h.ge_on_compl).trans_eq
        (Measure.restrict_add_restrict_compl h.measurableSet)
    · exact (add_le_add h.le_on le_rfl).trans_eq
        (Measure.restrict_add_restrict_compl h.measurableSet)

/-- **Twice the common mass is the deficit from maximal variation distance.**
Let $\mu,\nu$ be finite positive measures on $X$. Let $\mu\wedge\nu$ be their greatest common
lower bound in the order of measures. The total variation distance, normalized as
$d(\mu,\nu)=|\mu-\nu|(X)$ without a factor of one half, satisfies
$d(\mu,\nu)+2(\mu\wedge\nu)(X)=\mu(X)+\nu(X)$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9B, Exercise 5,
p. 278, https://measure.axler.net/; the book asks for the equality case. The formula for the
full deficit is derived here using a Hahn separator. -/
theorem tvDist_add_twice_inf_mass (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist μ ν + 2 * (μ ⊓ ν).real univ = μ.real univ + ν.real univ := by
  obtain ⟨H, h⟩ := exists_isHahnDecomposition μ ν
  rw [h.tvDist_eq, h.inf_eq_restrict_add, measureReal_add_apply,
    measureReal_restrict_apply_univ, measureReal_restrict_apply_univ]
  linarith [measureReal_add_measureReal_compl (μ := μ) h.measurableSet,
    measureReal_add_measureReal_compl (μ := ν) h.measurableSet]

/-- **Maximal total variation distance characterizes mutual singularity.**
For finite positive measures $\mu,\nu$ on one measurable space $X$, the total variation norm
of their signed difference equals $\mu(X)+\nu(X)$ if and only if $\mu$ and $\nu$ are mutually
singular. Here the norm is the entire mass of the variation measure, not half that mass.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9B, Exercise 5,
p. 278, with §9A, Definition 9.15 and Example 9.16, p. 263, https://measure.axler.net/. -/
theorem mutuallySingular_iff_tvDist_eq_mass_add (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : μ ⟂ₘ ν ↔ tvDist μ ν = μ.real univ + ν.real univ := by
  refine ⟨tvDist_of_mutuallySingular, fun h ↦ ?_⟩
  have hz : (μ ⊓ ν).real univ = 0 := by linarith [tvDist_add_twice_inf_mass μ ν]
  let := isFiniteMeasure_of_le μ (inf_le_left : μ ⊓ ν ≤ μ)
  rw [measureReal_eq_zero_iff, Measure.measure_univ_eq_zero] at hz
  exact Measure.mutuallySingular_iff_disjoint.mpr (disjoint_iff.mpr hz)

end MeasureTheory
