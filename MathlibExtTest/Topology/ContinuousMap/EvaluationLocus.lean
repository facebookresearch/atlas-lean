/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ContinuousMap.EvaluationLocus

/-! # Compact-open evaluation at good and bad points in the same space -/

open ContinuousMap ContinuousMap.EvaluationLocus Set Topology Filter
namespace EvaluationLocusTest

-- Adjoin an isolated point to the rational line. With the very same function-space topology
-- and the same zero map, joint evaluation is continuous at that point and at no rational point.
example :
    let ev := fun p : C(ℚ ⊕ Unit, unitInterval) × (ℚ ⊕ Unit) => p.1 p.2
    ContinuousAt ev (const _ 0, Sum.inr ()) ∧
      ∀ q : ℚ, ¬ ContinuousAt ev (const _ 0, Sum.inl q) := by
  intro ev; constructor
  · apply (at_zero_iff _).mpr
    let K := range (Sum.inr : Unit → ℚ ⊕ Unit)
    exact ⟨K, isCompact_range continuous_inr, isOpen_range_inr.mem_nhds (mem_range_self ())⟩
  · intro q h
    obtain ⟨K, hK, hq⟩ := (at_zero_iff _).mp h
    have hc : IsCompact ((Sum.inl : ℚ → ℚ ⊕ Unit) ⁻¹' K) :=
      Topology.IsClosedEmbedding.inl.isCompact_preimage hK
    have bad := mem_interior_iff_mem_nhds.mpr (continuous_inl.continuousAt.preimage_mem_nhds hq)
    rw [Rat.interior_compact_eq_empty hc] at bad; exact bad

-- The rational counterexample detects failure of sequentiality of the *product*. It also
-- rules out any continuous uncurrying of the identity family, not just a method of building one.
example : ¬ SequentialSpace (C(ℚ, unitInterval) × ℚ) ∧
    ¬ ∃ F : C(C(ℚ, unitInterval) × ℚ, unitInterval), ∀ f q, F (f, q) = f q := by
  constructor
  · intro h
    exact rational.2 0 rational.1.continuous.continuousAt
  · rintro ⟨F, hF⟩
    have e : (F : C(ℚ, unitInterval) × ℚ → unitInterval) = fun p => p.1 p.2 :=
      funext fun p => hF p.1 p.2
    exact rational.2 0 (e ▸ F.continuous).continuousAt

-- Hausdorffness of the source is not necessary for evaluation: even a non-Hausdorff
-- indiscrete two-point space has continuous evaluation for all target spaces.
section
local instance : TopologicalSpace Bool := ⊤
local instance : IndiscreteTopology Bool := ⟨rfl⟩
example (Y : Type*) [TopologicalSpace Y] : ¬ T2Space Bool ∧
    Continuous (fun p : C(Bool, Y) × Bool => p.1 p.2) := by
  constructor
  · intro h; exact Bool.false_ne_true (Inseparable.all false true).eq
  · exact continuous_eval

-- Conversely, a fixed two-point indiscrete target does not detect local compactness of ℚ.
example : (¬ LocallyCompactSpace ℚ) ∧ Continuous (fun p : C(ℚ, Bool) × ℚ => p.1 p.2) := by
  refine ⟨fun h => ?_, continuous_of_indiscreteTopology⟩
  exact rational.2 0 (continuous_iff_locallyCompact.mpr h).continuousAt
end

end EvaluationLocusTest
