/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Instances.Discrete

/-! # Recovering a right-continuous count from threshold times -/

@[expose] public section

open Filter Set
open scoped NNReal Topology

namespace ProbabilityTheory.PoissonProcess

/-- **Threshold times of monotone right-continuous counts.** A nondecreasing right-continuous
counting path that ever reaches a level $k$ has reached it at time $t$ precisely when its first
hitting time of $k$ is at most $t$. Right continuity includes the hitting time itself.

Source: derived here by showing that the upward-closed threshold set is closed. -/
theorem le_count_iff_hittingTime_le_of_rightContinuous {Ω : Type*} {N : ℝ≥0 → Ω → ℕ}
    {ω : Ω} (hmono : Monotone fun t ↦ N t ω)
    (hright : IsRightContinuous fun t ↦ N t ω)
    {k : ℕ} (hne : {t | k ≤ N t ω}.Nonempty) (t : ℝ≥0) :
    k ≤ N t ω ↔ hittingTime N k ω ≤ t := by
  let A : Set ℝ≥0 := {t | k ≤ N t ω}
  have hc : IsClosed A := by
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro a ha
    change ¬ k ≤ N a ω at ha
    have h := isRightContinuous_iff_continuousWithinAt_Ici.mp hright a
    have hs : {N a ω} ∈ 𝓝 (N a ω) := mem_nhds_discrete.2 (mem_singleton _)
    have hh := eventually_nhdsWithin_iff.mp (h.preimage_mem_nhdsWithin hs)
    filter_upwards [hh] with b hb
    change ¬ k ≤ N b ω
    intro hk
    by_cases hab : a ≤ b
    · exact ha ((mem_singleton_iff.mp (hb hab)) ▸ hk)
    · exact ha (hk.trans (hmono (le_of_not_ge hab)))
  have hbound : BddBelow A := OrderBot.bddBelow A
  have hhit : sInf A ∈ A := hc.csInf_mem hne hbound
  change t ∈ A ↔ sInf A ≤ t
  exact ⟨fun ht ↦ csInf_le hbound ht, fun ht ↦ hhit.trans (hmono ht)⟩

/-- **Counts determined by their hitting times.** Two nondecreasing right-continuous count paths
that attain every level and have the same hitting times agree at every time.

Source: derived here by comparing the attained levels at each time. -/
theorem count_eq_of_hittingTime_eq {Ω Ω' : Type*} {N : ℝ≥0 → Ω → ℕ} {M : ℝ≥0 → Ω' → ℕ}
    {ω : Ω} {ω' : Ω'} (hN : Monotone fun t ↦ N t ω) (hM : Monotone fun t ↦ M t ω')
    (hrN : IsRightContinuous fun t ↦ N t ω) (hrM : IsRightContinuous fun t ↦ M t ω')
    (hreachN : ∀ k, {t | k ≤ N t ω}.Nonempty) (hreachM : ∀ k, {t | k ≤ M t ω'}.Nonempty)
    (h : ∀ k, hittingTime N k ω = hittingTime M k ω') (t : ℝ≥0) : N t ω = M t ω' := by
  have hs (k : ℕ) : k ≤ N t ω ↔ k ≤ M t ω' := by
    rw [le_count_iff_hittingTime_le_of_rightContinuous hN hrN (hreachN k) t,
      le_count_iff_hittingTime_le_of_rightContinuous hM hrM (hreachM k) t, h k]
  exact le_antisymm ((hs _).1 le_rfl) ((hs _).2 le_rfl)

end ProbabilityTheory.PoissonProcess
