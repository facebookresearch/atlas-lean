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

/-- **The supremum of a right-continuous function on `[0, T]` is a countable supremum.** -/
theorem iSup_eq_biSup_of_rightContinuous {T : ℝ} (hT : 0 ≤ T) (f : Icc (0 : ℝ) T → ℝ≥0∞)
    (hf : ∀ a, ContinuousWithinAt f (Ioi a) a) :
    ⨆ t, f t = ⨆ t ∈ (range fun q : ℚ => projIcc 0 T hT q) ∪ {⟨T, hT, le_rfl⟩}, f t := by
  set D : Set (Icc (0 : ℝ) T) := (range fun q : ℚ => projIcc 0 T hT q) ∪ {⟨T, hT, le_rfl⟩}
  refine le_antisymm (iSup_le fun t => ?_) (iSup₂_le fun t _ => le_iSup f t)
  set c := ⨆ t ∈ D, f t
  rcases eq_or_lt_of_le t.2.2 with htT | htT
  · have : t = ⟨T, hT, le_rfl⟩ := Subtype.ext htT
    rw [this]
    exact le_iSup₂ (f := fun t (_ : t ∈ D) => f t) _ (Or.inr rfl)
  · have hcl : t ∈ closure (D ∩ Ioi t) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right (t : ℝ) hε) htT)
      have hqT : (q : ℝ) ∈ Icc 0 T :=
        ⟨t.2.1.trans hq1.le, (hq2.trans_le (min_le_right _ _)).le⟩
      refine ⟨projIcc 0 T hT q, ⟨Or.inl ⟨q, rfl⟩, ?_⟩, ?_⟩
      · change t < projIcc 0 T hT q
        rw [← Subtype.coe_lt_coe, projIcc_of_mem hT hqT]
        exact hq1
      · rw [Subtype.dist_eq, projIcc_of_mem hT hqT, Real.dist_eq, abs_sub_comm,
          abs_of_pos (sub_pos.mpr hq1)]
        linarith [hq2.trans_le (min_le_left _ _)]
    have h1 := (hf t).mono (inter_subset_right (s := D)) |>.mem_closure_image hcl
    have h2 : f '' (D ∩ Ioi t) ⊆ Iic c := by
      rintro _ ⟨s, ⟨hsD, -⟩, rfl⟩
      exact le_iSup₂ (f := fun t (_ : t ∈ D) => f t) s hsD
    exact closure_minimal h2 isClosed_Iic h1

end Measurability

end WantedExt.Biology.HamiltonJacobiLimitWanted
