/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ContinuousMap.PointwiseInterval
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Analysis.Real.Cardinality

/-! # Pointwise local bases, G-delta singletons and moving isolated peaks -/

open Set Filter Topology ContinuousMap.PointwiseInterval
noncomputable section
namespace PointwiseIntervalTest

-- The zero singleton is Gδ on the interval, but the zero map has no countable local base.
example :
    let z : {f : unitInterval → unitInterval // Continuous f} := ⟨0, continuous_const⟩
    IsGδ {z} ∧ ¬ (𝓝 z).IsCountablyGenerated := by
  intro z
  refine ⟨singleton_isGδ_iff.mpr inferInstance, fun h => ?_⟩
  exact (not_le_of_gt zero_lt_one) (Cardinal.Real.Icc_countable_iff.mp
    (Set.countable_coe_iff.mp (countable_basis_iff.mp h)))

-- Without T₁, even an uncountable domain can give a first-countable pointwise space: on
-- an indiscrete copy of ℝ, every interval-valued continuous function is constant.
section
local instance : TopologicalSpace (ULift ℝ) := ⊤
local instance : IndiscreteTopology (ULift ℝ) := ⟨rfl⟩
example : ¬ Countable (ULift ℝ) ∧
    FirstCountableTopology {f : ULift ℝ → unitInterval // Continuous f} := by
  refine ⟨not_countable, ?_⟩
  let ev : {f : ULift ℝ → unitInterval // Continuous f} ≃ₜ unitInterval :=
    { toFun := fun f => f.val (ULift.up 0)
      invFun := fun y => ⟨fun _ => y, continuous_const⟩
      left_inv := fun f => Subtype.ext (funext fun x =>
        ((Inseparable.all (ULift.up 0) x).map f.property).eq)
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_apply _).comp continuous_subtype_val
      continuous_invFun := (continuous_pi fun _ => continuous_id).subtype_mk _ }
  exact ev.isEmbedding.firstCountableTopology
end

private lemma clopen (n : ℕ) : IsClopen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
  refine ⟨isClosed_singleton, ?_⟩
  simpa using OnePoint.isOpenMap_coe _ (isOpen_discrete ({n} : Set ℕ))

private def peak (n : ℕ) : C(OnePoint ℕ, unitInterval) :=
  (LocallyConstant.charFn unitInterval (clopen n)).toContinuousMap

-- Countability of the domain restores first countability, not equality of the two topologies.
-- On the compact convergent sequence the nth isolated-point indicator converges pointwise to
-- zero but never enters the compact-open neighborhood consisting of maps avoiding one.
example :
    let z : {f : OnePoint ℕ → unitInterval // Continuous f} := ⟨0, continuous_const⟩
    (𝓝 z).IsCountablyGenerated ∧
      Tendsto (fun n : ℕ => (⟨peak n, (peak n).continuous⟩ : {f // Continuous f})) atTop (𝓝 z) ∧
      ¬ Tendsto peak atTop (𝓝 (ContinuousMap.const _ (0 : unitInterval))) := by
  intro z
  refine ⟨countable_basis_iff.mpr (inferInstanceAs (Countable (Option ℕ))), ?_, ?_⟩
  · apply tendsto_subtype_rng.mpr; apply tendsto_pi_nhds.mpr; intro x
    have hz : ∀ᶠ n : ℕ in atTop, peak n x = 0 := by
      induction x using OnePoint.rec with
      | infty =>
        exact Eventually.of_forall fun n =>
          (LocallyConstant.charFn_eq_zero _ _ (clopen n)).mpr (by simp)
      | coe j =>
        filter_upwards [eventually_gt_atTop j] with n hn
        apply (LocallyConstant.charFn_eq_zero unitInterval (j : OnePoint ℕ) (clopen n)).mpr
        simpa using ne_of_lt hn
    exact tendsto_const_nhds.congr' (hz.mono fun _ h => h.symm)
  · intro h
    have small : ∀ᶠ n : ℕ in atTop, MapsTo (peak n) univ ({1} : Set unitInterval)ᶜ :=
      h.eventually (ContinuousMap.eventually_mapsTo isCompact_univ isClosed_singleton.isOpen_compl
        (fun _ _ => (zero_ne_one : (0 : unitInterval) ≠ 1)))
    obtain ⟨n, hn⟩ := small.exists
    exact hn (mem_univ (n : OnePoint ℕ))
      ((LocallyConstant.charFn_eq_one unitInterval _ (clopen n)).mpr rfl)

end PointwiseIntervalTest
