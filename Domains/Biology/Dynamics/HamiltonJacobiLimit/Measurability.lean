/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Cadlag
public import Domains.Biology.Dynamics.StochasticCRNRegeneration
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Measurability of the path-distance events

Draft. The path at a fixed time is a measurable function of the initial population and the
steps; the uniform distance of the interpolated exponents to a fixed continuous function at a
fixed time is a function of the path, hence almost everywhere measurable; by right continuity
the supremum over times is a countable supremum; and by separability of the time changes the
infimum in `pathEDist` is a countable infimum.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Biology.Dynamics.StochasticCRNRegeneration
open MathlibExt.Probability.Process
open scoped ENNReal NNReal

namespace Measurability

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

/-- **The path at a fixed time is a measurable function of the steps.** -/
theorem measurable_path (q : S → ℝ) (x : S) (s : ℝ) :
    Measurable fun η : ℕ → (S → S) × ℝ => JumpHold.path q x η s := by
  classical
  apply measurable_to_countable'
  intro y
  have hT : ∀ n, MeasurableSet {η : ℕ → (S → S) × ℝ | s < JumpHold.jumpTime q x η n} :=
    fun n => measurableSet_lt measurable_const (measurable_jumpTime q x n)
  have hst : ∀ n, MeasurableSet {η : ℕ → (S → S) × ℝ | JumpHold.stateAt q n x s η = y} := by
    intro n
    have h := (JumpHold.measurable_stateAt (q := q) n x).comp
      (measurable_const.prodMk measurable_id : Measurable fun η : ℕ → (S → S) × ℝ => (s, η))
    exact h (measurableSet_singleton y)
  have heq : (fun η => JumpHold.path q x η s) ⁻¹' {y} =
      (⋃ n, ({η | s < JumpHold.jumpTime q x η n} ∩
          ⋂ m ∈ Finset.range n, {η | ¬ s < JumpHold.jumpTime q x η m}) ∩
        {η | JumpHold.stateAt q n x s η = y}) ∪
      ({η | ∀ n, ¬ s < JumpHold.jumpTime q x η n} ∩ {_η | x = y}) := by
    ext η
    simp only [mem_preimage, mem_singleton_iff, JumpHold.path, mem_union, mem_iUnion,
      mem_inter_iff, mem_ofPred_eq, mem_iInter, Finset.mem_range]
    by_cases h : ∃ n, s < JumpHold.jumpTime q x η n
    · simp only [h, ↓reduceDIte]
      constructor
      · intro hy
        left
        refine ⟨Nat.find h, ⟨Nat.find_spec h, fun m hm => Nat.find_min h hm⟩, hy⟩
      · rintro (⟨n, ⟨hn, hmin⟩, hy⟩ | ⟨hno, -⟩)
        · have : Nat.find h = n := (Nat.find_eq_iff h).2 ⟨hn, fun m hm => hmin m hm⟩
          rw [this]; exact hy
        · exact absurd h (by push Not; exact fun n => not_lt.mp (hno n))
    · simp only [h, ↓reduceDIte]
      push Not at h
      constructor
      · intro hy; right; exact ⟨fun n => not_lt.mpr (h n), hy⟩
      · rintro (⟨n, ⟨hn, -⟩, -⟩ | ⟨-, hy⟩)
        · exact absurd hn (not_lt.mpr (h n))
        · exact hy
  rw [heq]
  refine MeasurableSet.union (MeasurableSet.iUnion fun n => ?_) ?_
  · refine ((hT n).inter ?_).inter (hst n)
    exact MeasurableSet.biInter (Finset.range n).countable_toSet fun m _ => (hT m).compl
  · have hset : {η : ℕ → (S → S) × ℝ | ∀ n, ¬ s < JumpHold.jumpTime q x η n} =
        ⋂ n, {η | s < JumpHold.jumpTime q x η n}ᶜ := by
      ext η; simp
    rw [hset]
    refine (MeasurableSet.iInter fun n => (hT n).compl).inter ?_
    by_cases hxy : x = y
    · simp [hxy]
    · simp [hxy]

theorem measurable_path_prod (q : S → ℝ) (s : ℝ) :
    Measurable fun p : S × (ℕ → (S → S) × ℝ) => JumpHold.path q p.1 p.2 s :=
  measurable_from_prod_countable_right fun x => measurable_path q x s

end Measurability

end WantedExt.Biology.HamiltonJacobiLimitWanted
