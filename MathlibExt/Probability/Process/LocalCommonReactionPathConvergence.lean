/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionCouplingLimit

/-! # Convergence of local common-reaction-path couplings

The proof constructs local driver blocks on a fixed split sample, controls cells with multiple
counts, and separately aligns each component's jumps. Finite lattice-grid observations
transfer the whole-path tests back to the original probability space. The nonemptiness hypothesis
is retained as stated by the source; the argument uses only finiteness of the reaction family.

## References

* [D. F. Anderson and M. Koyama, *An asymptotic relationship between coupling methods for
  stochastically modeled population processes* (v2, §§3–4, Theorem 4.8 and the split-rate
  instance of Theorem 4.9, pp. 4–18)][andersonkoyama2014coupling].
-/

@[expose] public section

namespace WantedExt.Biology.LocalCommonReactionPathWanted

open ProbabilityTheory.ReactionTimeChange

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators Topology

/-- Local common-reaction-path couplings converge weakly to the split coupling as the
partition mesh tends to zero, in the product J1 Skorokhod topology on
`D_{ℝ^d}[0,∞) × D_{ℝ^d}[0,∞)`. This is convergence of the joint laws of whole paths,
tested against every bounded continuous real function on that product.

The source assumes a nonempty finite reaction family, non-explosive càdlàg processes,
and measurable nonnegative rates.
Here non-explosion is expressed by finite integrated reaction clocks; the path-valued
random variables are Borel measurable. The two components share an integer-valued initial
state, with common law `μ₀` across the couplings, independent of their Poisson drivers.
Reaction vectors are integer valued and rates are defined measurably on `ℝ^d`, as in the
source's Theorem 4.9, so the equations describe the network on `ℤ^d`. No dependence between
the two probability spaces is imposed.

David F. Anderson and Masanori Koyama, "An asymptotic relationship between coupling methods
for stochastically modeled population processes", arXiv:1403.3127 (2014), Sections 3–4,
Theorem 4.8 (the split rates are the corresponding instance of Theorem 4.9),
https://doi.org/10.48550/arXiv.1403.3127. -/
theorem localCRP_tendsto_splitCoupling
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (d R : ℕ) (_hR : 0 < R) (P : Measure Ω) (P' : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (μ₀ : Measure (Fin d → ℤ)) (x₀ : Ω → Fin d → ℤ) (x₀' : Ω' → Fin d → ℤ)
    (hx₀ : HasLaw x₀ μ₀ P) (hx₀' : HasLaw x₀' μ₀ P')
    (ζ : Fin R → Fin d → ℤ) (rate rate' : Fin R → (Fin d → ℝ) → ℝ≥0)
    (hrate : ∀ k, Measurable (rate k)) (hrate' : ∀ k, Measurable (rate' k))
    (s : ℕ → ℕ → ℝ≥0) (hs : ∀ n, IsPartition (s n))
    (hmesh : Tendsto (fun n => partitionMesh (s n)) atTop (𝓝 0))
    (Xsc Zsc : Ω → ReactionPath d) (Xcrp Zcrp : ℕ → Ω' → ReactionPath d)
    (Ysc : Fin 3 × Fin R → ℝ≥0 → Ω → ℕ)
    (Ycrp : ℕ → Fin R × ℕ → ℝ≥0 → Ω' → ℕ)
    (hsc : IsSplitCoupling d R P x₀ ζ rate rate' Xsc Zsc Ysc)
    (hcrp : ∀ n, IsLocalCRPCoupling d R P' x₀' ζ rate rate' (s n) (Xcrp n) (Zcrp n) (Ycrp n)) :
    ∀ f : ReactionPath d × ReactionPath d → ℝ,
      Continuous f → (∃ C : ℝ, ∀ p, |f p| ≤ C) →
      Tendsto (fun n => ∫ ω, f (Xcrp n ω, Zcrp n ω) ∂P') atTop
        (𝓝 (∫ ω, f (Xsc ω, Zsc ω) ∂P)) := by
  classical
  intro f hf ⟨C, hC⟩
  obtain ⟨N, hm, hsc'⟩ := hsc.exists_measurable_drivers
  choose N' hm' hcrp' using fun n ↦ (hcrp n).exists_measurable_drivers
  let a (n : ℕ) := ∫ ω, f (Xcrp n ω, Zcrp n ω) ∂P'
  let b := ∫ ω, f (Xsc ω, Zsc ω) ∂P
  change Tendsto a atTop (𝓝 b)
  by_contra hno
  rw [Metric.tendsto_atTop] at hno
  push Not at hno
  obtain ⟨ε, hε, hbad⟩ := hno
  have hafter (n : ℕ) : ∃ j : ℕ,
      partitionMesh (s j) ≤ (2⁻¹ : ℝ≥0∞) ^ n ∧ ε ≤ dist (a j) b := by
    have hpos : 0 < (2⁻¹ : ℝ≥0∞) ^ n := ENNReal.pow_pos (ENNReal.inv_pos.mpr (by simp)) n
    obtain ⟨L, hL⟩ := eventually_atTop.mp (hmesh.eventually (eventually_lt_nhds hpos))
    obtain ⟨j, hj, hb⟩ := hbad L
    exact ⟨j, (hL j hj).le, hb⟩
  choose j hj hbad' using hafter
  have hfast : Tendsto (fun n ↦ a (j n)) atTop (𝓝 b) :=
    localCRP_tests_tendsto_of_geometric_mesh hx₀ hx₀' ζ rate rate' hrate hrate'
      (fun n ↦ s (j n)) (fun n ↦ hs (j n)) hj hsc' (fun n ↦ hcrp' (j n))
      hm (fun n ↦ hm' (j n)) hf hC
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp hfast) ε hε).exists
  exact (hbad' n).not_gt hn

end WantedExt.Biology.LocalCommonReactionPathWanted
