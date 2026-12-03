/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.SizeDependent

/-! Tests for the population-size-dependent branching process: events on explicit populations,
the jump law and the holding rate of the Yule process at its founding population, a jump rate
read off `holdRate_mul_jumpPMF`, and a non-vacuity witness for Cheek's assumptions: the Yule
process (each individual replaced by two offspring at rate `1`, Cheek's Example 2.6 of
exponential growth) sampled at the deterministic times `κ + 1`, which is almost surely never
extinct. -/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion

namespace MathlibExtTest.Probability.BranchingProcess.SizeDependent

open ProbabilityTheory.SizeDependentBranching

/-- The children of `[0]` when it is replaced by two offspring. -/
example : children [0] 2 = {[0, 0], [0, 1]} := by decide

/-- A death removes the individual. -/
example : replace {[0], [1]} [1] 0 = {[0]} := by decide

/-- A birth of two offspring replaces `[0]` by `[0, 0]` and `[0, 1]`. -/
example : replace {[0], [1]} [0] 2 = {[1], [0, 0], [0, 1]} := by decide

/-- The rates of the Yule process: every individual is replaced by two offspring at rate `1`. -/
noncomputable def yule : ℕ → ℝ≥0 := fun i ↦ if i = 2 then 1 else 0

theorem eventRate_yule : eventRate yule = 1 := by
  rw [eventRate, tsum_eq_single 2 (fun j hj ↦ by simp [yule, hj])]
  simp [yule]

theorem isActive_yule_root : IsActive (fun _ ↦ yule) {[]} := by
  refine ⟨Finset.singleton_nonempty _, ?_, ?_⟩ <;> simp [eventRate_yule]

/-- At the founding population the Yule process waits for an exponential time of rate `1`. -/
example : holdRate (fun _ ↦ yule) {[]} = 1 := by
  rw [holdRate_of_isActive isActive_yule_root, eventRate_yule]
  simp

/-- From the founding population the only event is the birth of the two children of the root. -/
example : jumpPMF (fun _ ↦ yule) {[]} = PMF.pure {[0], [1]} := by
  ext B
  have h := holdRate_mul_jumpPMF isActive_yule_root B
  rw [holdRate_of_isActive isActive_yule_root, eventRate_yule] at h
  simp only [Finset.card_singleton, Nat.cast_one, ENNReal.toReal_one, mul_one,
    ENNReal.ofReal_one, one_mul, Finset.sum_singleton] at h
  rw [h, tsum_eq_single 2 (fun j hj ↦ by simp [yule, hj]), PMF.pure_apply]
  have : replace {[]} [] 2 = {[0], [1]} := by decide
  simp [yule, this]

/-- The growth rate of the Yule process is `1`. -/
theorem growthRate_yule : growthRate yule = 1 := by
  rw [growthRate, tsum_eq_single 2 (fun j hj ↦ by simp [yule, hj])]
  norm_num [yule]

/-- Under the Yule rates no event empties a nonempty population. -/
theorem jumpPMF_yule_empty {A : Finset (List ℕ)} (hA : A.Nonempty) :
    jumpPMF (fun _ ↦ yule) A ∅ = 0 := by
  have hact : IsActive (fun _ ↦ yule) A := ⟨hA, by simp [eventRate_yule], by simp [eventRate_yule]⟩
  have h := holdRate_mul_jumpPMF hact ∅
  have hsum : (∑ u ∈ A, ∑' j, if (∅ : Finset (List ℕ)) = replace A u j then
      ((fun _ ↦ yule) A.card j : ℝ≥0∞) else 0) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [tsum_eq_single 2 (fun j hj ↦ by simp [yule, hj])]
    have hne : (∅ : Finset (List ℕ)) ≠ replace A u 2 := by
      intro h
      have : u ++ [0] ∈ replace A u 2 := by
        simp [replace, children]
      rw [← h] at this
      simp at this
    simp [hne]
  rw [hsum, mul_eq_zero] at h
  rcases h with h | h
  · exact absurd h (ENNReal.ofReal_pos.2 (holdRate_pos _ _)).ne'
  · exact h

theorem measurableSet_singleton_empty : MeasurableSet ({∅} : Set (Finset (List ℕ))) := by
  have : ({∅} : Set (Finset (List ℕ))) = ⋂ a : List ℕ, {s | a ∉ s} := by
    ext s
    simp [Finset.eq_empty_iff_forall_notMem]
  rw [this]
  exact MeasurableSet.iInter fun a ↦ measurableSet_notMem_finset a

/-- Almost surely every step of the Yule process maps each nonempty population to a nonempty one:
the step at index `k` sends `A` to a draw from `jumpPMF A`, which never empties `A`. -/
theorem ae_steps_nonempty :
    ∀ᵐ ω ∂(stepLaw fun _ ↦ yule), ∀ k (A : Finset (List ℕ)), A.Nonempty →
      ((ω k).1 A).Nonempty := by
  rw [ae_all_iff]
  intro k
  rw [ae_all_iff]
  intro A
  by_cases hA : A.Nonempty
  swap
  · exact Eventually.of_forall fun _ h ↦ absurd h hA
  have hmp : MeasurePreserving (fun ω : Steps ↦ (ω k).1 A) (stepLaw fun _ ↦ yule)
      (jumpPMF (fun _ ↦ yule) A).toMeasure := by
    have h1 := measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ JumpHold.stepMeasure (jumpPMF fun _ ↦ yule)) k
    have := ProbabilityTheory.isProbabilityMeasure_expMeasure (r := 1) one_pos
    have h2 := measurePreserving_fst (μ := Measure.infinitePi fun x ↦
      (jumpPMF (fun _ ↦ yule) x).toMeasure) (ν := ProbabilityTheory.expMeasure 1)
    have h3 := measurePreserving_eval_infinitePi
      (fun x ↦ (jumpPMF (fun _ ↦ yule) x).toMeasure) A
    exact h3.comp (h2.comp h1)
  have hae : ∀ᵐ B ∂(jumpPMF (fun _ ↦ yule) A).toMeasure, B.Nonempty := by
    rw [ae_iff]
    have : {B : Finset (List ℕ) | ¬ B.Nonempty} = {∅} := by
      ext B
      simp [Finset.not_nonempty_iff_eq_empty]
    rw [this, PMF.toMeasure_apply_singleton _ _ measurableSet_singleton_empty,
      jumpPMF_yule_empty hA]
  exact (hmp.quasiMeasurePreserving.ae hae).mono fun _ h _ ↦ h

/-- Along steps that never empty a nonempty population, the state after any number of jumps of
a nonempty population is nonempty. -/
theorem stateAt_nonempty {q : Finset (List ℕ) → ℝ} :
    ∀ (n : ℕ) (ω : Steps), (∀ k (A : Finset (List ℕ)), A.Nonempty → ((ω k).1 A).Nonempty) →
      ∀ (x : Finset (List ℕ)) (s : ℝ), x.Nonempty → (JumpHold.stateAt q n x s ω).Nonempty := by
  intro n
  induction n with
  | zero => intro ω _ x s hx; exact hx
  | succ n ih =>
    intro ω hω x s hx
    simp only [JumpHold.stateAt]
    split_ifs
    · exact hx
    · exact ih _ (fun k A hA ↦ hω (1 + k) A hA) _ _ (hω 0 x hx)

/-- Along steps that never empty a nonempty population, the Yule population is nonempty at every
time. -/
theorem size_yule_ne_zero {ω : Steps}
    (hω : ∀ k (A : Finset (List ℕ)), A.Nonempty → ((ω k).1 A).Nonempty) (t : ℝ≥0) :
    size (fun _ ↦ yule) ω t ≠ 0 := by
  rw [size, Ne, Finset.card_eq_zero, ← Ne, ← Finset.nonempty_iff_ne_empty, population,
    JumpHold.path]
  split_ifs
  · exact stateAt_nonempty _ ω hω _ _ (Finset.singleton_nonempty _)
  · exact Finset.singleton_nonempty _

/-- An event that holds almost surely has probability `1`, measurable or not. -/
theorem measure_eq_one_of_ae {μ : Measure Steps} [IsProbabilityMeasure μ] {p : Steps → Prop}
    (h : ∀ᵐ ω ∂μ, p ω) : μ {ω | p ω} = 1 := by
  refine le_antisymm prob_le_one ?_
  have h0 : μ {ω | p ω}ᶜ = 0 := by rw [Set.compl_ofPred]; exact ae_iff.1 h
  calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
    _ ≤ μ {ω | p ω} + μ {ω | p ω}ᶜ := measure_univ_le_add_compl _
    _ = μ {ω | p ω} := by rw [h0, add_zero]

/-- **Non-vacuity of Cheek's assumptions**: the Yule process, for every `κ`, with the
deterministic sampling times `κ + 1` and intrinsic rates `yule`, satisfies
`IsGeneralizedLogistic`; it is almost surely never extinct. -/
theorem isGeneralizedLogistic_yule :
    IsGeneralizedLogistic (fun _ _ ↦ yule) yule (fun κ _ ↦ (κ + 1 : ℝ≥0)) where
  secondMoment := by
    refine ⟨4, by simp, fun κ n _ ↦ ?_⟩
    rw [tsum_eq_single 2 (fun j hj ↦ by simp [yule, hj])]
    norm_num [yule]
  growthRate_pos := by rw [growthRate_yule]; exact one_pos
  localRates := by
    refine ⟨id, tendsto_id, ?_⟩
    simp
  pos κ _ := by positivity
  isStoppingTime κ t := MeasurableSet.const _
  tendsto_atTop t := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ⌈(t : ℝ)⌉₊] with κ hκ
    have : ¬ ((κ : ℝ≥0) + 1 ≤ t) := by
      intro h
      have h1 : (t : ℝ) ≤ ⌈(t : ℝ)⌉₊ := Nat.le_ceil _
      have h2 : (⌈(t : ℝ)⌉₊ : ℝ) + 1 ≤ κ := by exact_mod_cast hκ
      have h3 : (κ : ℝ) + 1 ≤ t := by exact_mod_cast h
      linarith
    simp [this]
  superlinear := by
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1, one_pos, ?_⟩
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun κ ↦ ?_)
    refine (measure_eq_one_of_ae ?_).symm
    filter_upwards [ae_steps_nonempty] with ω hω t _
    have hN := size_yule_ne_zero hω t
    refine ⟨hN, ?_⟩
    show 1 / (size (fun _ ↦ yule) ω t : ℝ) ^ (1 / 2 : ℝ) ≤ growthRate yule
    rw [growthRate_yule]
    have hN1 : (1 : ℝ) ≤ size (fun _ ↦ yule) ω t := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
    have : (1 : ℝ) ≤ (size (fun _ ↦ yule) ω t : ℝ) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow hN1 (by norm_num)
    rw [div_le_one (by linarith)]
    exact this

/-- The intrinsic rates of the witness have finite mean, as `IsGeneralizedLogistic.tsum_mul_ne_top`
gives for the intrinsic rates of any family that satisfies Cheek's assumptions. -/
example : ∑' i : ℕ, (i : ℝ≥0∞) * yule i ≠ ⊤ :=
  isGeneralizedLogistic_yule.tsum_mul_ne_top

end MathlibExtTest.Probability.BranchingProcess.SizeDependent
