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
    simpa only [RealExponentNetwork.stoichiometricSubspace, Set.range_eq_empty,
      Submodule.span_empty, Submodule.mem_bot] using hv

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
  simp [ConservationReduction.reducedHomeostasisMatrix, jacobian_identity, submatrix_apply,
    Fin.succAbove]

example (k : Empty → ℝ) (x : Fin 2 → ℝ) (hx : ∀ i, 0 < x i) :
    ∃ g : ℝ → Fin 2 → ℝ, g (x 0) = x ∧ deriv (fun t => g t 1) (x 0) = 0 := by
  let i : coordinates.rows := ⟨0, Finset.mem_univ _⟩
  obtain ⟨g, hbranch, hiff⟩ := coordinates.total_robustness_iff k x hx
    (by simp [RealExponentNetwork.massActionField]) (by simp [jacobian_identity]) i
  refine ⟨g, ?_, ?_⟩
  · simpa [i, coordinates, single_dotProduct] using hbranch.1
  · have hminor : (coordinates.reducedHomeostasisMatrix k x i).det = 0 := by
      simp [i, ConservationReduction.reducedHomeostasisMatrix, jacobian_identity, submatrix_apply,
        Fin.succAbove]
    simpa [i, coordinates, single_dotProduct, Fin.last] using hiff.mpr hminor

-- The opposite boundary: one kinetic species, with inflow and linear outflow and no laws.
-- Its zero-by-zero homeostasis minor is one, so the input does affect the output.
private def birthDeath : RealExponentNetwork (Fin 1) Bool where
  src r := if r then 1 else 0
  prod r := if r then 0 else 1

private noncomputable def kinetic : ConservationReduction birthDeath where
  rows := ∅
  law i := False.elim (Finset.notMem_empty i.val i.property)
  mem_iff v := by
    constructor
    · intro _ i
      exact False.elim (Finset.notMem_empty i.val i.property)
    · intro _
      have he : (1 : Fin 1 → ℝ) ∈ birthDeath.stoichiometricSubspace := by
        apply Submodule.subset_span
        exact ⟨false, by simp [birthDeath, RealExponentNetwork.reactionVector]⟩
      convert birthDeath.stoichiometricSubspace.smul_mem (v 0) he using 1
      ext j
      rw [Fin.eq_zero j]
      simp
  detects _ hv := funext fun j => hv j (by simp)

private theorem kinetic_map : kinetic.equilibriumMap (fun _ => 1) = fun x => 1 - x := by
  funext x j
  rw [Fin.eq_zero j]
  simp [ConservationReduction.equilibriumMap, kinetic, birthDeath,
    RealExponentNetwork.massActionField, RealExponentNetwork.reactionVector, sub_eq_add_neg,
    add_comm]

example : ∃ g : ℝ → Fin 1 → ℝ, g 1 = 1 ∧ deriv (fun t => g t 0) 1 ≠ 0 := by
  have hJ : (kinetic.reducedJacobian (fun _ => 1) 1).det ≠ 0 := by
    have hd : HasFDerivAt (fun y : Fin 1 → ℝ => 1 - y) (-ContinuousLinearMap.id ℝ _) 1 :=
      (hasFDerivAt_id _).const_sub _
    rw [ConservationReduction.reducedJacobian, kinetic_map, hd.fderiv, det_fin_one]
    simp [LinearMap.toMatrix'_apply]
  have heq : birthDeath.massActionField (fun _ => 1) 1 = 0 := by
    have h := congrFun kinetic_map (1 : Fin 1 → ℝ)
    simpa [kinetic, ConservationReduction.equilibriumMap] using h
  obtain ⟨g, hg, hiff⟩ := kinetic.rate_homeostasis_iff (fun _ => 1) 1 (fun _ => one_pos)
    heq false 0 (by simp [kinetic]) (c := 1) one_ne_zero (by
      ext j
      rw [Fin.eq_zero j]
      simp [birthDeath, RealExponentNetwork.reactionVector]) hJ
  exact ⟨g, hg.1, fun hz => one_ne_zero (by simpa only [det_fin_zero] using hiff.mp hz)⟩

end ReducedHomeostasisMatrixTest
