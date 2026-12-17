/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.SelfReplicator
public import Mathlib.Tactic.NormNum

open WantedExt.Biology.SelfReplicatorWanted

namespace DomainsTest.Biology.Dynamics.SelfReplicator

#check @selfReplicatorModel

-- The hypotheses are satisfiable: unit nutrient quality and half-saturation constant, the
-- constant full allocation `α = 1`, and the initial state `(1, 1/2)`.
example : ∃ (E_M K : ℝ) (α : ℝ → ℝ) (p₀ r₀ : ℝ),
    0 < E_M ∧ 0 < K ∧ AEMeasurable α (MeasureTheory.volume.restrict (Set.Ici 0)) ∧
      (∀ t : ℝ, 0 ≤ t → α t ∈ Set.Icc 0 1) ∧ 0 < p₀ ∧ r₀ ∈ Set.Ioo 0 1 :=
  ⟨1, 1, fun _ => 1, 1, 1 / 2, one_pos, one_pos, aemeasurable_const,
    fun _ _ => ⟨zero_le_one, le_rfl⟩, one_pos, by norm_num⟩

-- The characterization read off the bundle: a solution has its growth rate given by the
-- formula at every nonnegative time.
example (E_M K : ℝ) (hE_M : 0 < E_M) (hK : 0 < K) (α : ℝ → ℝ)
    (hα_measurable : AEMeasurable α (MeasureTheory.volume.restrict (Set.Ici 0)))
    (hα_range : ∀ t : ℝ, 0 ≤ t → α t ∈ Set.Icc 0 1) (p₀ r₀ : ℝ) (hp₀ : 0 < p₀)
    (hr₀ : r₀ ∈ Set.Ioo 0 1) (p r μ : ℝ → ℝ)
    (h : (selfReplicatorModel E_M K hE_M hK α hα_measurable hα_range p₀ r₀ hp₀ hr₀).1 p r μ)
    (t : ℝ) (ht : 0 ≤ t) : μ t = (p t / (K + p t)) * r t :=
  (((selfReplicatorModel E_M K hE_M hK α hα_measurable hα_range p₀ r₀ hp₀ hr₀).2
    p r μ).1 h).2.2.2.2.2 t ht

end DomainsTest.Biology.Dynamics.SelfReplicator
