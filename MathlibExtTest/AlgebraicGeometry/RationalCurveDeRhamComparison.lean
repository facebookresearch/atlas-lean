/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RationalCurveGaugeMaps
import MathlibExt.AlgebraicGeometry.RationalCurveDeRhamComparison

/-! # Clients of the punctured-line de Rham comparison and gauge maps -/

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.RegularSingularConnections
open MathlibExt.AlgebraicGeometry.NativeRationalCurveRealizations
open WantedExt.AlgebraicGeometry.NativeRationalCurveRealizationWanted

-- In particular the shifted complex of the rank-zero connection has the same derived Hom functor.
example (S : Finset ℂ)
    [HasSheafify (Opens.grothendieckTopology (puncturedLine S)) (ModuleCat.{0} ℂ)]
    (A : Matrix (Fin 0) (Fin 0) RationalFunctions) (hA : PolesWithin S A)
    (D : AnalyticConnectionDeRhamData S 0 A hA) (T : _) :
    (T ⟶ ordinaryCurveDR S A hA D) ≃ (T ⟶ horizontalDR S A hA) :=
  Iso.homCongr (Iso.refl _) (actual_curve_de_rham_horizontal_iso S A hA D)

-- A rectangular zero gauge kills every solution, even before restricting to an individual stalk.
example (S : Finset ℂ) (δ : RationalDerivative) {r s : ℕ}
    (A : Matrix (Fin r) (Fin r) RationalFunctions) (B : Matrix (Fin s) (Fin s) RationalFunctions)
    (hA : PolesWithin S A) (hB : PolesWithin S B)
    (hG : PolesWithin S (0 : Matrix (Fin s) (Fin r) RationalFunctions))
    (U : Opens (puncturedLine S)) (v : solutionSections S A hA U) :
    ∃ P : CurveGaugeSource S A hA B hB 0 hG,
      P.drMap.hom.app (op U) ((solutionUnit S A hA).app (op U) v) = 0 := by
  have hh : HorizontalMatrix δ A B (0 : Matrix (Fin s) (Fin r) RationalFunctions) := by
    intro i j
    simp
  let P := actual_curve_horizontal_matrix_maps S A δ B 0 hA hB hG hh
  obtain ⟨w, hw, he⟩ := P.drValues U v
  have zw : w = 0 := by
    apply Subtype.ext
    funext z
    by_cases hz : z ∈ ambientOpen S U
    · ext i
      simpa [evaluatedAt, evaluated, Matrix.mulVec, dotProduct] using hw z hz i
    · exact w.2.1 z hz
  rw [zw] at he
  exact ⟨P, he.trans (((solutionUnit S B hB).app (op U)).hom.map_zero)⟩

#print axioms actual_curve_de_rham_horizontal_iso
#print axioms actual_curve_horizontal_matrix_maps
