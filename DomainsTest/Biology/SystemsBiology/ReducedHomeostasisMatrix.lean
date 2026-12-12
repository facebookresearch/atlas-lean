/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.ReducedHomeostasisMatrix

open Domains.Biology.SystemsBiology MathlibExt.Biology.Dynamics Matrix

namespace ReducedHomeostasisMatrixTest

-- With two conserved species and no reactions, each coordinate is its own total.
private def inert : RealExponentNetwork (Fin 2) Empty := ⟨Empty.elim, Empty.elim⟩

private noncomputable def coordinates : ConservationReduction inert where
  rows := Finset.univ
  law i := Pi.single i.val 1
  mem_iff v := by
    simp only [RealExponentNetwork.stoichiometricSubspace, Set.range_eq_empty,
      Submodule.span_empty, Submodule.mem_bot, single_dotProduct, one_mul]
    exact ⟨fun h i => congrFun h i.val, fun h => funext fun j => h ⟨j, Finset.mem_univ j⟩⟩
  detects hv _ := by
    simpa [RealExponentNetwork.stoichiometricSubspace] using hv

private theorem map_identity (k : Empty → ℝ) : coordinates.equilibriumMap k = id := by
  funext x i
  simp [ConservationReduction.equilibriumMap, coordinates, single_dotProduct]

private theorem jacobian_identity (k : Empty → ℝ) (x : Fin 2 → ℝ) :
    coordinates.reducedJacobian k x = 1 := by
  simp [ConservationReduction.reducedJacobian, map_identity]

-- The output (second species) is insensitive to the first total but not its own.
example (k : Empty → ℝ) (x : Fin 2 → ℝ) :
    (coordinates.reducedHomeostasisMatrix k x 0).det = 0 ∧
    (coordinates.reducedHomeostasisMatrix k x 1).det = 1 := by
  simp [ConservationReduction.reducedHomeostasisMatrix, jacobian_identity, det_fin_one,
    submatrix_apply, one_apply, Fin.succAbove]

example (k : Empty → ℝ) (x : Fin 2 → ℝ) (hx : ∀ i, 0 < x i) :
    ∃ g : ℝ → Fin 2 → ℝ, g (x 0) = x ∧ deriv (fun t => g t 1) (x 0) = 0 := by
  let i : coordinates.rows := ⟨0, Finset.mem_univ _⟩
  obtain ⟨g, hbranch, hiff⟩ := coordinates.total_robustness_iff k x hx
    (by simp [RealExponentNetwork.massActionField]) (by simp [jacobian_identity]) i
  refine ⟨g, ?_, ?_⟩
  · simpa [i, coordinates, single_dotProduct] using hbranch.1
  · have hminor : (coordinates.reducedHomeostasisMatrix k x i).det = 0 := by
      simp [i, ConservationReduction.reducedHomeostasisMatrix, jacobian_identity, det_fin_one,
        submatrix_apply, one_apply, Fin.succAbove]
    simpa [i, coordinates, single_dotProduct, Fin.last] using hiff.mpr hminor

end ReducedHomeostasisMatrixTest
