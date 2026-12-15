/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Chemistry.Symmetry.AmmoniaC3vSplit

/-!
# Concrete internal-mode tests for the ammonia C3v model

The four displacement patterns below occupy the two axis and two standard-plane
components of the actual rigid-motion quotient. They model symmetry classes of
stretching and bending at the specified rational geometry. No frequencies or
experimental equilibrium angle are asserted.
-/

@[expose] public section

noncomputable section

namespace Chemistry.Symmetry.AmmoniaC3vTest

open Chemistry.Symmetry Chemistry.Symmetry.AmmoniaC3v
open MathlibExt.RepresentationTheory.PermutationFinThree
open scoped Matrix

/-- Uniform relative radial expansion of the three hydrogen positions. -/
def symmetricStretch : Fin 4 → Fin 3 → ℝ := positions

/-- Equal symmetric off-diagonal changes, with zero radial strain to first order. -/
def symmetricBend : Fin 4 → Fin 3 → ℝ :=
  ![0, ![0, 1 / 2, 1 / 2], ![1 / 2, 0, 1 / 2], ![1 / 2, 1 / 2, 0]]

/-- Opposite radial changes on the first two hydrogen bonds. -/
def asymmetricStretch : Fin 4 → Fin 3 → ℝ :=
  ![0, ![1, 0, 0], ![0, -1, 0], 0]

/-- Opposite symmetric off-diagonal changes in two bond-angle coordinates. -/
def asymmetricBend : Fin 4 → Fin 3 → ℝ :=
  ![0, ![0, 0, -1 / 2], ![0, 0, 1 / 2], ![-1 / 2, 1 / 2, 0]]

private lemma modes_mk (mN mH : ℝ) (u : Fin 4 → Fin 3 → ℝ) :
    internalAxisStandardEquiv mN mH (Submodule.Quotient.mk u) =
      (axisStandardEquiv (strainCoordinatesEquiv (strainMap u)).1,
        axisStandardEquiv (strainCoordinatesEquiv (strainMap u)).2) := by
  change (axisStandardEquiv (internalCartesianEquiv mN mH (Submodule.Quotient.mk u)).1,
    axisStandardEquiv (internalCartesianEquiv mN mH (Submodule.Quotient.mk u)).2) = _
  rw [internalCartesianEquiv_mk]

private lemma axis_ones : axisStandardEquiv ![1, 1, 1] = (1, 0) := by
  apply Prod.ext
  · norm_num [axisStandardEquiv, coordinateMean, coordinateSum]
  · apply Subtype.ext
    ext k
    fin_cases k <;> norm_num [axisStandardEquiv, coordinateMean, coordinateSum]

private lemma plane_difference :
    axisStandardEquiv ![1, -1, 0] = (0, standardVector 1 (-1)) := by
  apply Prod.ext
  · norm_num [axisStandardEquiv, coordinateMean, coordinateSum]
  · apply Subtype.ext
    ext k
    fin_cases k <;>
      norm_num [axisStandardEquiv, coordinateMean, coordinateSum, standardVector,
        standardCoordinatesEquiv]

/-- The symmetric radial stretch occupies the first A1 component. -/
example (mN mH : ℝ) :
    internalAxisStandardEquiv mN mH (Submodule.Quotient.mk symmetricStretch) =
      ((1, 0), (0, 0)) := by
  rw [modes_mk]
  have h : strainCoordinatesEquiv (strainMap symmetricStretch) = (![1, 1, 1], 0) := by
    apply Prod.ext <;> ext k <;> fin_cases k <;>
      norm_num [strainCoordinatesEquiv, strainMap, relativeMatrix, symmetricStretch, positions]
  rw [h, axis_ones, map_zero]
  rfl

/-- The symmetric angular change occupies the second A1 component. -/
example (mN mH : ℝ) :
    internalAxisStandardEquiv mN mH (Submodule.Quotient.mk symmetricBend) =
      ((0, 0), (1, 0)) := by
  rw [modes_mk]
  have h : strainCoordinatesEquiv (strainMap symmetricBend) = (0, ![1, 1, 1]) := by
    apply Prod.ext <;> ext k <;> fin_cases k <;>
      norm_num [strainCoordinatesEquiv, strainMap, relativeMatrix, symmetricBend]
  rw [h, axis_ones, map_zero]
  rfl

/-- The opposite radial stretch occupies the first E component. -/
example (mN mH : ℝ) :
    internalAxisStandardEquiv mN mH (Submodule.Quotient.mk asymmetricStretch) =
      ((0, standardVector 1 (-1)), (0, 0)) := by
  rw [modes_mk]
  have h : strainCoordinatesEquiv (strainMap asymmetricStretch) = (![1, -1, 0], 0) := by
    apply Prod.ext <;> ext k <;> fin_cases k <;>
      norm_num [strainCoordinatesEquiv, strainMap, relativeMatrix, asymmetricStretch]
  rw [h, plane_difference, map_zero]
  rfl

/-- The opposite angular changes occupy the second E component. -/
example (mN mH : ℝ) :
    internalAxisStandardEquiv mN mH (Submodule.Quotient.mk asymmetricBend) =
      ((0, 0), (0, standardVector 1 (-1))) := by
  rw [modes_mk]
  have h : strainCoordinatesEquiv (strainMap asymmetricBend) = (0, ![1, -1, 0]) := by
    apply Prod.ext <;> ext k <;> fin_cases k <;>
      norm_num [strainCoordinatesEquiv, strainMap, relativeMatrix, asymmetricBend]
  rw [h, plane_difference, map_zero]
  rfl

/-- Translating every nucleus by the same vector is zero in the actual internal quotient. -/
example (mN mH : ℝ) (t : Fin 3 → ℝ) :
    (Submodule.Quotient.mk (fun _ : Fin 4 => t) :
      InternalModeSpace (masses mN mH) positions) = 0 := by
  apply (internalCartesianEquiv mN mH).injective
  rw [internalCartesianEquiv_mk, map_zero]
  apply Prod.ext <;> ext k <;> fin_cases k <;>
    simp [strainCoordinatesEquiv, strainMap, relativeMatrix]

/-- All six Cartesian symmetries fix the symmetric stretch class. -/
example (mN mH : ℝ) (g : Equiv.Perm (Fin 3)) :
    internalRepresentation mN mH g (Submodule.Quotient.mk symmetricStretch) =
      Submodule.Quotient.mk symmetricStretch := by
  apply (internalCartesianEquiv mN mH).injective
  rw [internalCartesianEquiv_equivariant, internalCartesianEquiv_mk]
  have h : strainCoordinatesEquiv (strainMap symmetricStretch) = (![1, 1, 1], 0) := by
    apply Prod.ext <;> ext k <;> fin_cases k <;>
      norm_num [strainCoordinatesEquiv, strainMap, relativeMatrix, symmetricStretch, positions]
  rw [h]
  change (cartesianRepresentation g ![1, 1, 1], cartesianRepresentation g 0) = _
  rw [map_zero]
  apply Prod.ext
  · rw [cartesianRepresentation_apply]
    ext k
    change (![1, 1, 1] : Fin 3 → ℝ) (g.symm k) = ![1, 1, 1] k
    generalize g.symm k = j
    fin_cases j <;> fin_cases k <;> rfl
  · rfl

end Chemistry.Symmetry.AmmoniaC3vTest
