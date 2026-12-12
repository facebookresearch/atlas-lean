/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.GreensFunctionRatios

/-!
# Tests for Green's function ratios for a killed Markov chain

Pointwise extraction of the ratio identity on `Fin 2 × Fin 2` through
`MeasureTheory.ae_iff_of_countable`, Dirac path-measure computations with the full
target set (both `stoppedGreen` and `retainedOccupation` count times `0` and `1`),
and a constant Dirac chain on which the conditional sampling hypothesis is proved.
-/

namespace DomainsTest.Biology.GreensFunctionRatios

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.GreensFunctionRatiosWanted
open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure)
open scoped ENNReal

/-- Pointwise form of `greenRatio_eq_conditionalSamplingRatio`: at a coordinate of
positive retained-occupation mass, the Green's function ratio equals the conditional
sampling ratio, by `MeasureTheory.ae_iff_of_countable`. -/
private theorem greenRatio_at
    (P : Kernel (Fin 2 × Fin 2) (Fin 2 × Fin 2)) [IsMarkovKernel P]
    (μ : Measure (Fin 2 × Fin 2)) [IsProbabilityMeasure μ]
    (T : Set (Fin 2 × Fin 2)) (hT : MeasurableSet T)
    (π : Kernel (Fin 2) (Fin 2)) [IsMarkovKernel π]
    (hcsd : ∀ᵐ z ∂retainedOccupation (markovChainMeasure P μ) T, ∀ n : ℕ,
      0 < (markovChainMeasure P μ) (killedCoordinateEvent T n z) →
        (cond (markovChainMeasure P μ) (killedCoordinateEvent T n z)).map
          (fun ω => (ω n).2) = π z)
    (z₀ : Fin 2)
    (y ybar : Fin 2)
    (hstep : 0 < P (z₀, y) {(z₀, ybar)})
    (hz : 0 < retainedOccupation (markovChainMeasure P μ) T {z₀})
    (hfinite : retainedOccupation (markovChainMeasure P μ) T {z₀} < ⊤)
    (hdenom : 0 < π z₀ {ybar}) :
    (stoppedGreen (markovChainMeasure P μ) T {(z₀, y)}).toReal /
        (stoppedGreen (markovChainMeasure P μ) T {(z₀, ybar)}).toReal =
      (π z₀ {y}).toReal / (π z₀ {ybar}).toReal := by
  have hmain : ∀ᵐ z ∂retainedOccupation (markovChainMeasure P μ) T, ∀ (y ybar : Fin 2)
      (hstep : 0 < P (z, y) {(z, ybar)})
      (hz : 0 < retainedOccupation (markovChainMeasure P μ) T {z})
      (hfinite : retainedOccupation (markovChainMeasure P μ) T {z} < ⊤)
      (hdenom : 0 < π z {ybar}),
        (stoppedGreen (markovChainMeasure P μ) T {(z, y)}).toReal /
            (stoppedGreen (markovChainMeasure P μ) T {(z, ybar)}).toReal =
          (π z {y}).toReal / (π z {ybar}).toReal :=
    greenRatio_eq_conditionalSamplingRatio P μ T hT π hcsd
  exact (MeasureTheory.ae_iff_of_countable.mp hmain) z₀ hz.ne' y ybar hstep hz hfinite
    hdenom

/-! ### Pointwise ratios at distinct coordinates -/

example (P : Kernel (Fin 2 × Fin 2) (Fin 2 × Fin 2)) [IsMarkovKernel P]
    (μ : Measure (Fin 2 × Fin 2)) [IsProbabilityMeasure μ]
    (T : Set (Fin 2 × Fin 2)) (hT : MeasurableSet T)
    (π : Kernel (Fin 2) (Fin 2)) [IsMarkovKernel π]
    (hcsd : ∀ᵐ z ∂retainedOccupation (markovChainMeasure P μ) T, ∀ n : ℕ,
      0 < (markovChainMeasure P μ) (killedCoordinateEvent T n z) →
        (cond (markovChainMeasure P μ) (killedCoordinateEvent T n z)).map
          (fun ω => (ω n).2) = π z)
    (hstep : 0 < P (0, 1) {(0, 0)})
    (hz : 0 < retainedOccupation (markovChainMeasure P μ) T {0})
    (hfinite : retainedOccupation (markovChainMeasure P μ) T {0} < ⊤)
    (hdenom : 0 < π 0 {0}) :
    (stoppedGreen (markovChainMeasure P μ) T {(0, 1)}).toReal /
        (stoppedGreen (markovChainMeasure P μ) T {(0, 0)}).toReal =
      (π 0 {1}).toReal / (π 0 {0}).toReal :=
  greenRatio_at P μ T hT π hcsd 0 1 0 hstep hz hfinite hdenom

example (P : Kernel (Fin 2 × Fin 2) (Fin 2 × Fin 2)) [IsMarkovKernel P]
    (μ : Measure (Fin 2 × Fin 2)) [IsProbabilityMeasure μ]
    (T : Set (Fin 2 × Fin 2)) (hT : MeasurableSet T)
    (π : Kernel (Fin 2) (Fin 2)) [IsMarkovKernel π]
    (hcsd : ∀ᵐ z ∂retainedOccupation (markovChainMeasure P μ) T, ∀ n : ℕ,
      0 < (markovChainMeasure P μ) (killedCoordinateEvent T n z) →
        (cond (markovChainMeasure P μ) (killedCoordinateEvent T n z)).map
          (fun ω => (ω n).2) = π z)
    (hstep : 0 < P (1, 0) {(1, 1)})
    (hz : 0 < retainedOccupation (markovChainMeasure P μ) T {1})
    (hfinite : retainedOccupation (markovChainMeasure P μ) T {1} < ⊤)
    (hdenom : 0 < π 1 {1}) :
    (stoppedGreen (markovChainMeasure P μ) T {(1, 0)}).toReal /
        (stoppedGreen (markovChainMeasure P μ) T {(1, 1)}).toReal =
      (π 1 {0}).toReal / (π 1 {1}).toReal :=
  greenRatio_at P μ T hT π hcsd 1 0 1 hstep hz hfinite hdenom

/-! ### Dirac computations with the full target -/

/-- The constant path at `(0, 0)`, used for the Dirac computations below. -/
private def constPath : ℕ → Fin 2 × Fin 2 := fun _ => (0, 0)

/-- With the full target, the stopping time is `1` on every path. -/
private theorem tau_univ_eq_one (ω : ℕ → Fin 2 × Fin 2) :
    hittingAfter (fun n ω => ω n) Set.univ 1 ω = ((1 : ℕ) : WithTop ℕ) := by
  simp

/-- With the full target, time `n` is retained exactly when `n ≤ 1`. -/
private theorem retained_univ_iff (n : ℕ) (ω : ℕ → Fin 2 × Fin 2) :
    (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) Set.univ 1 ω ↔ n ≤ 1 := by
  rw [tau_univ_eq_one ω]
  exact WithTop.coe_le_coe

/-- The retained-time sum over `ℕ` counts times `0` and `1`. -/
private theorem tsum_retained_univ :
    (∑' n : ℕ, (if n ≤ 1 then (1 : ℝ≥0∞) else 0)) = 2 := by
  have hsupp : ∀ n : ℕ, n ∉ ({0, 1} : Finset ℕ) →
      (if n ≤ 1 then (1 : ℝ≥0∞) else 0) = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [ite_eq_right (by omega : ¬ n ≤ 1)]
  rw [tsum_eq_sum (s := {0, 1}) hsupp, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1),
    ite_eq_left (by decide : (0 : ℕ) ≤ 1), ite_eq_left (by decide : (1 : ℕ) ≤ 1)]
  exact one_add_one_eq_two

/-- On the Dirac path measure at the constant `(0, 0)` path with the full target,
`stoppedGreen` of `{(0, 0)}` counts times `0` and `1`. -/
private theorem stoppedGreen_dirac_univ :
    stoppedGreen (Measure.dirac constPath) Set.univ ({(0, 0)} : Set (Fin 2 × Fin 2)) =
      2 := by
  have hiff : ∀ n : ℕ, (((n : WithTop ℕ) ≤
      hittingAfter (fun n ω => ω n) Set.univ 1 constPath ∧
      constPath n ∈ ({(0, 0)} : Set (Fin 2 × Fin 2))) ↔ n ≤ 1) := by
    intro n
    constructor
    · intro h
      exact (retained_univ_iff n constPath).mp h.1
    · intro h
      exact ⟨(retained_univ_iff n constPath).mpr h, rfl⟩
  unfold stoppedGreen
  rw [lintegral_dirac]
  simp only [hiff]
  exact tsum_retained_univ

/-- On the Dirac path measure at the constant `(0, 0)` path with the full target,
the retained occupation of `{0}` counts times `0` and `1`. -/
private theorem retainedOccupation_dirac_univ_zero :
    retainedOccupation (Measure.dirac constPath) Set.univ ({0} : Set (Fin 2)) = 2 := by
  have hper : ∀ n : ℕ,
      (((Measure.dirac constPath).restrict
        {ω | (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) Set.univ 1 ω}).map
        (fun ω : ℕ → Fin 2 × Fin 2 => (ω n).1)) {0}
      = (if n ≤ 1 then (1 : ℝ≥0∞) else 0) := by
    intro n
    have hf : Measurable (fun ω : ℕ → Fin 2 × Fin 2 => (ω n).1) :=
      measurable_fst.comp (measurable_pi_apply n)
    by_cases hn : n ≤ 1
    · rw [ite_eq_left hn]
      have hR : {ω : ℕ → Fin 2 × Fin 2 |
          (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) Set.univ 1 ω} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact (retained_univ_iff n ω).mpr hn
      rw [hR, Measure.restrict_univ, Measure.map_dirac' hf,
        Measure.dirac_apply_of_mem (rfl : (constPath n).1 ∈ ({0} : Set (Fin 2)))]
    · rw [ite_eq_right hn]
      have hR : {ω : ℕ → Fin 2 × Fin 2 |
          (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) Set.univ 1 ω} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hle
        exact hn ((retained_univ_iff n ω).mp hle)
      rw [hR, Measure.restrict_empty, Measure.map_zero]
      simp
  have hsum : (∑' n : ℕ, (((Measure.dirac constPath).restrict
      {ω | (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) Set.univ 1 ω}).map
      (fun ω : ℕ → Fin 2 × Fin 2 => (ω n).1)) {0}) = 2 := by
    rw [tsum_congr hper]
    exact tsum_retained_univ
  unfold retainedOccupation
  rw [Measure.sum_apply _ (measurableSet_singleton 0)]
  exact hsum

/-- On the Dirac path measure at the constant `(0, 0)` path with the full target,
the retained occupation of `{1}` vanishes. -/
private theorem retainedOccupation_dirac_univ_one :
    retainedOccupation (Measure.dirac constPath) Set.univ ({1} : Set (Fin 2)) = 0 := by
  have hper : ∀ n : ℕ,
      (((Measure.dirac constPath).restrict
        {ω | (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) Set.univ 1 ω}).map
        (fun ω : ℕ → Fin 2 × Fin 2 => (ω n).1)) {1} = 0 := by
    intro n
    have hf : Measurable (fun ω : ℕ → Fin 2 × Fin 2 => (ω n).1) :=
      measurable_fst.comp (measurable_pi_apply n)
    by_cases hn : n ≤ 1
    · have hR : {ω : ℕ → Fin 2 × Fin 2 |
          (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) Set.univ 1 ω} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact (retained_univ_iff n ω).mpr hn
      have hfst : (constPath n).1 = 0 := rfl
      have hnot : (constPath n).1 ∉ ({1} : Set (Fin 2)) := by
        rw [hfst]
        decide
      rw [hR, Measure.restrict_univ, Measure.map_dirac' hf,
        Measure.dirac_apply' _ (measurableSet_singleton 1),
        Set.indicator_of_notMem hnot]
    · have hR : {ω : ℕ → Fin 2 × Fin 2 |
          (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) Set.univ 1 ω} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hle
        exact hn ((retained_univ_iff n ω).mp hle)
      rw [hR, Measure.restrict_empty, Measure.map_zero]
      simp
  have hsum : (∑' n : ℕ, (((Measure.dirac constPath).restrict
      {ω | (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) Set.univ 1 ω}).map
      (fun ω : ℕ → Fin 2 × Fin 2 => (ω n).1)) {1}) = 0 :=
    tsum_congr hper |>.trans tsum_zero
  unfold retainedOccupation
  rw [Measure.sum_apply _ (measurableSet_singleton 1)]
  exact hsum

/-- The retained occupation of `{0}` is positive on the Dirac instance. -/
example : 0 < retainedOccupation (Measure.dirac constPath) Set.univ ({0} : Set (Fin 2)) := by
  rw [retainedOccupation_dirac_univ_zero]
  norm_num

/-- The retained occupation of `{0}` is finite on the Dirac instance. -/
example : retainedOccupation (Measure.dirac constPath) Set.univ ({0} : Set (Fin 2)) < ⊤ := by
  rw [retainedOccupation_dirac_univ_zero]
  norm_num

/-! ### Constant Dirac chain with proved conditional sampling hypothesis -/

/-- The constant transition kernel at `(0, 0)`. -/
private noncomputable def constKernel : Kernel (Fin 2 × Fin 2) (Fin 2 × Fin 2) :=
  Kernel.const _ (Measure.dirac (0, 0))

/-- The Dirac initial law at `(0, 0)`. -/
private noncomputable def diracInit : Measure (Fin 2 × Fin 2) := Measure.dirac (0, 0)

/-- The constant conditional sampling kernel at `0`. -/
private noncomputable def constPi : Kernel (Fin 2) (Fin 2) := Kernel.const _ (Measure.dirac 0)

private instance : IsMarkovKernel constKernel := by
  unfold constKernel
  infer_instance

private instance : IsProbabilityMeasure diracInit := by
  unfold diracInit
  infer_instance

private instance : IsMarkovKernel constPi := by
  unfold constPi
  infer_instance

/-- Composing a kernel on the left of a Dirac measure evaluates the kernel. -/
private theorem comp_dirac_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] (η : Kernel α β) (a : α) (s : Set β)
    (hs : MeasurableSet s) : (η ∘ₘ Measure.dirac a) s = η a s := by
  rw [Measure.bind_apply hs (Kernel.aemeasurable η), lintegral_dirac]

/-- On the constant Dirac chain, the time-`1` law is the Dirac at `(0, 0)`. -/
private theorem map_eval_one_constChain :
    Measure.map (fun ω : ℕ → Fin 2 × Fin 2 => ω 1)
      (markovChainMeasure constKernel diracInit) = Measure.dirac (0, 0) := by
  change Measure.map (fun ω : ℕ → Fin 2 × Fin 2 => ω (0 + 1)) _ = _
  unfold markovChainMeasure Kernel.trajMeasure
  rw [Measure.map_comp _ _ (measurable_pi_apply (0 + 1)), Kernel.map_traj_succ_self]
  unfold diracInit
  rw [Measure.map_dirac]
  ext s hs
  rw [comp_dirac_apply _ _ s hs]
  unfold MathlibExt.Probability.MarkovChainConstruction.markovLiftKernel constKernel
  rw [Kernel.comap_apply, Kernel.const_apply]

/-- On the constant Dirac chain, the time-`0` first-coordinate law is Dirac at `0`. -/
private theorem map_fst_zero_constChain :
    Measure.map (fun ω : ℕ → Fin 2 × Fin 2 => (ω 0).1)
      (markovChainMeasure constKernel diracInit) = Measure.dirac 0 := by
  have h0 := MathlibExt.Probability.MarkovChainConstruction.markovChainMeasure_initial_distribution
    constKernel diracInit
  have hfst : (fun ω : ℕ → Fin 2 × Fin 2 => (ω 0).1)
      = Prod.fst ∘ (fun ω : ℕ → Fin 2 × Fin 2 => ω 0) := rfl
  rw [hfst, ← Measure.map_map measurable_fst (measurable_pi_apply 0), h0]
  unfold diracInit
  rw [Measure.map_dirac]

/-- On the constant Dirac chain, the time-`1` first-coordinate law is Dirac at `0`. -/
private theorem map_fst_one_constChain :
    Measure.map (fun ω : ℕ → Fin 2 × Fin 2 => (ω 1).1)
      (markovChainMeasure constKernel diracInit) = Measure.dirac 0 := by
  have hfst : (fun ω : ℕ → Fin 2 × Fin 2 => (ω 1).1)
      = Prod.fst ∘ (fun ω : ℕ → Fin 2 × Fin 2 => ω 1) := rfl
  rw [hfst, ← Measure.map_map measurable_fst (measurable_pi_apply 1), map_eval_one_constChain,
    Measure.map_dirac]

/-- On the constant Dirac chain, the time-`0` second-coordinate law is Dirac at `0`. -/
private theorem map_snd_zero_constChain :
    Measure.map (fun ω : ℕ → Fin 2 × Fin 2 => (ω 0).2)
      (markovChainMeasure constKernel diracInit) = Measure.dirac 0 := by
  have h0 := MathlibExt.Probability.MarkovChainConstruction.markovChainMeasure_initial_distribution
    constKernel diracInit
  have hsnd : (fun ω : ℕ → Fin 2 × Fin 2 => (ω 0).2)
      = Prod.snd ∘ (fun ω : ℕ → Fin 2 × Fin 2 => ω 0) := rfl
  rw [hsnd, ← Measure.map_map measurable_snd (measurable_pi_apply 0), h0]
  unfold diracInit
  rw [Measure.map_dirac]

/-- On the constant Dirac chain, the time-`1` second-coordinate law is Dirac at `0`. -/
private theorem map_snd_one_constChain :
    Measure.map (fun ω : ℕ → Fin 2 × Fin 2 => (ω 1).2)
      (markovChainMeasure constKernel diracInit) = Measure.dirac 0 := by
  have hsnd : (fun ω : ℕ → Fin 2 × Fin 2 => (ω 1).2)
      = Prod.snd ∘ (fun ω : ℕ → Fin 2 × Fin 2 => ω 1) := rfl
  rw [hsnd, ← Measure.map_map measurable_snd (measurable_pi_apply 1), map_eval_one_constChain,
    Measure.map_dirac]

/-- On the constant Dirac chain, every retained time has first-coordinate law Dirac at `0`. -/
private theorem map_fst_constChain_le (n : ℕ) (hn : n ≤ 1) :
    Measure.map (fun ω : ℕ → Fin 2 × Fin 2 => (ω n).1)
      (markovChainMeasure constKernel diracInit) = Measure.dirac 0 := by
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · exact map_fst_zero_constChain
  · exact map_fst_one_constChain

/-- On the constant Dirac chain, every retained time has second-coordinate law Dirac at `0`. -/
private theorem map_snd_constChain_le (n : ℕ) (hn : n ≤ 1) :
    Measure.map (fun ω : ℕ → Fin 2 × Fin 2 => (ω n).2)
      (markovChainMeasure constKernel diracInit) = Measure.dirac 0 := by
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · exact map_snd_zero_constChain
  · exact map_snd_one_constChain

/-- On the constant Dirac chain, the occupation mass at a retained time vanishes away from `0`. -/
private theorem per_time_vanish (n : ℕ) (hn : n ≤ 1) (z : Fin 2) (hne : z ≠ 0) :
    ((((markovChainMeasure constKernel diracInit).restrict
      {ω | (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) Set.univ 1 ω}).map
      (fun ω : ℕ → Fin 2 × Fin 2 => (ω n).1)) {z}) = 0 := by
  have hf : Measurable (fun ω : ℕ → Fin 2 × Fin 2 => (ω n).1) :=
    measurable_fst.comp (measurable_pi_apply n)
  have hzs : MeasurableSet ({z} : Set (Fin 2)) := measurableSet_singleton z
  rw [Measure.map_apply hf hzs, Measure.restrict_apply (hzs.preimage hf)]
  have hsub : ((fun ω : ℕ → Fin 2 × Fin 2 => (ω n).1) ⁻¹' {z} ∩
      {ω | (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) Set.univ 1 ω})
      ⊆ (fun ω : ℕ → Fin 2 × Fin 2 => (ω n).1) ⁻¹' {z} := Set.inter_subset_left
  have hmem : (0 : Fin 2) ∉ ({z} : Set (Fin 2)) := by
    simp only [Set.mem_singleton_iff]
    exact Ne.symm hne
  have h0 : (markovChainMeasure constKernel diracInit)
      ((fun ω : ℕ → Fin 2 × Fin 2 => (ω n).1) ⁻¹' {z}) = 0 := by
    have hmap := congrArg (fun m : Measure (Fin 2) => m {z}) (map_fst_constChain_le n hn)
    rw [Measure.map_apply hf hzs] at hmap
    rw [hmap, Measure.dirac_apply' _ hzs, Set.indicator_of_notMem hmem]
  exact measure_mono_null hsub h0

/-- On the constant Dirac chain, the occupation mass beyond time `1` vanishes. -/
private theorem per_time_beyond (n : ℕ) (hn : ¬ n ≤ 1) (z : Fin 2) :
    ((((markovChainMeasure constKernel diracInit).restrict
      {ω | (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) Set.univ 1 ω}).map
      (fun ω : ℕ → Fin 2 × Fin 2 => (ω n).1)) {z}) = 0 := by
  have hR : {ω : ℕ → Fin 2 × Fin 2 |
      (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) Set.univ 1 ω} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hle
    exact hn ((retained_univ_iff n ω).mp hle)
  rw [hR, Measure.restrict_empty, Measure.map_zero]
  simp

/-- On the constant Dirac chain, only `0` has nonzero retained occupation mass. -/
private theorem occupation_support_constChain (z : Fin 2)
    (hz : retainedOccupation (markovChainMeasure constKernel diracInit) Set.univ {z} ≠ 0) :
    z = 0 := by
  by_contra hne
  apply hz
  have hper : ∀ n : ℕ, ((((markovChainMeasure constKernel diracInit).restrict
      {ω | (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) Set.univ 1 ω}).map
      (fun ω : ℕ → Fin 2 × Fin 2 => (ω n).1)) {z}) = 0 := by
    intro n
    by_cases hn : n ≤ 1
    · exact per_time_vanish n hn z hne
    · exact per_time_beyond n hn z
  have hsum : (∑' n : ℕ, ((((markovChainMeasure constKernel diracInit).restrict
      {ω | (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) Set.univ 1 ω}).map
      (fun ω : ℕ → Fin 2 × Fin 2 => (ω n).1)) {z})) = 0 :=
    tsum_congr hper |>.trans tsum_zero
  unfold retainedOccupation
  rw [Measure.sum_apply _ (measurableSet_singleton z)]
  exact hsum

/-- The conditional sampling hypothesis holds on the constant Dirac chain. -/
private theorem hcsd_constChain :
    ∀ᵐ z ∂retainedOccupation (markovChainMeasure constKernel diracInit) Set.univ, ∀ n : ℕ,
      0 < (markovChainMeasure constKernel diracInit) (killedCoordinateEvent Set.univ n z) →
        (cond (markovChainMeasure constKernel diracInit)
          (killedCoordinateEvent Set.univ n z)).map (fun ω => (ω n).2) = constPi z := by
  rw [MeasureTheory.ae_iff_of_countable]
  intro z hne n hpos
  obtain rfl := occupation_support_constChain z hne
  by_cases hn2 : n ≤ 1
  · have hE : killedCoordinateEvent Set.univ n 0
        = (fun ω : ℕ → Fin 2 × Fin 2 => (ω n).1) ⁻¹' {0} := by
      ext ω
      simp only [killedCoordinateEvent, Set.mem_ofPred_eq, Set.mem_preimage,
        Set.mem_singleton_iff]
      constructor
      · intro h
        exact h.2
      · intro h
        exact ⟨(retained_univ_iff n ω).mpr hn2, h⟩
    have hf : Measurable (fun ω : ℕ → Fin 2 × Fin 2 => (ω n).1) :=
      measurable_fst.comp (measurable_pi_apply n)
    have hz : MeasurableSet ({0} : Set (Fin 2)) := measurableSet_singleton 0
    have hZn := map_fst_constChain_le n hn2
    have hρE : (markovChainMeasure constKernel diracInit)
        (killedCoordinateEvent Set.univ n 0) = 1 := by
      rw [hE, ← Measure.map_apply hf hz, hZn,
        Measure.dirac_apply_of_mem (rfl : (0 : Fin 2) ∈ ({0} : Set (Fin 2)))]
    have hset : (killedCoordinateEvent Set.univ n 0)ᶜ
        = (fun ω : ℕ → Fin 2 × Fin 2 => (ω n).1) ⁻¹' ({0} : Set (Fin 2))ᶜ := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff]
      rw [hE]
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
    have hnot0 : (0 : Fin 2) ∉ ({0} : Set (Fin 2))ᶜ := by simp
    have hcompl : (markovChainMeasure constKernel diracInit)
        (killedCoordinateEvent Set.univ n 0)ᶜ = 0 := by
      rw [hset, ← Measure.map_apply hf (hz.compl), hZn,
        Measure.dirac_apply' _ hz.compl, Set.indicator_of_notMem hnot0]
    have hae : ∀ᵐ ω ∂(markovChainMeasure constKernel diracInit),
        ω ∈ killedCoordinateEvent Set.univ n 0 :=
      mem_ae_iff.mpr hcompl
    have hcond : cond (markovChainMeasure constKernel diracInit)
        (killedCoordinateEvent Set.univ n 0)
        = markovChainMeasure constKernel diracInit := by
      unfold ProbabilityTheory.cond
      rw [hρE]
      simp only [inv_one, one_smul]
      exact Measure.restrict_eq_self_of_ae_mem hae
    rw [hcond, map_snd_constChain_le n hn2]
    unfold constPi
    rw [Kernel.const_apply]
  · exfalso
    have hE : killedCoordinateEvent (Set.univ : Set (Fin 2 × Fin 2)) n (0 : Fin 2) = ∅ := by
      ext ω
      simp only [killedCoordinateEvent, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hn2 ((retained_univ_iff n ω).mp h.1)
    rw [hE, measure_empty] at hpos
    exact lt_irrefl _ hpos

/-- On the constant Dirac chain, the retained occupation of `{0}` counts times `0` and `1`. -/
private theorem occupation_constChain_zero :
    retainedOccupation (markovChainMeasure constKernel diracInit) Set.univ
      ({0} : Set (Fin 2)) = 2 := by
  have hper : ∀ n : ℕ, ((((markovChainMeasure constKernel diracInit).restrict
      {ω | (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) Set.univ 1 ω}).map
      (fun ω : ℕ → Fin 2 × Fin 2 => (ω n).1)) {0})
    = (if n ≤ 1 then (1 : ℝ≥0∞) else 0) := by
    intro n
    have hf : Measurable (fun ω : ℕ → Fin 2 × Fin 2 => (ω n).1) :=
      measurable_fst.comp (measurable_pi_apply n)
    by_cases hn : n ≤ 1
    · rw [ite_eq_left hn]
      have hR : {ω : ℕ → Fin 2 × Fin 2 |
          (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) Set.univ 1 ω} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact (retained_univ_iff n ω).mpr hn
      rw [hR, Measure.restrict_univ, map_fst_constChain_le n hn,
        Measure.dirac_apply_of_mem (rfl : (0 : Fin 2) ∈ ({0} : Set (Fin 2)))]
    · rw [ite_eq_right hn]
      have hR : {ω : ℕ → Fin 2 × Fin 2 |
          (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) Set.univ 1 ω} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hle
        exact hn ((retained_univ_iff n ω).mp hle)
      rw [hR, Measure.restrict_empty, Measure.map_zero]
      simp
  have hsum : (∑' n : ℕ, ((((markovChainMeasure constKernel diracInit).restrict
      {ω | (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) Set.univ 1 ω}).map
      (fun ω : ℕ → Fin 2 × Fin 2 => (ω n).1)) {0})) = 2 := by
    rw [tsum_congr hper]
    exact tsum_retained_univ
  unfold retainedOccupation
  rw [Measure.sum_apply _ (measurableSet_singleton 0)]
  exact hsum

/-- On the constant Dirac chain, the Green's function ratio at `(0, 1)` and `(0, 0)`
equals the conditional sampling ratio, with every hypothesis proved. -/
example :
    (stoppedGreen (markovChainMeasure constKernel diracInit) Set.univ {(0, 1)}).toReal /
        (stoppedGreen (markovChainMeasure constKernel diracInit) Set.univ {(0, 0)}).toReal =
      (constPi 0 {1}).toReal / (constPi 0 {0}).toReal := by
  have hstep : 0 < constKernel (0, 1) ({(0, 0)} : Set (Fin 2 × Fin 2)) := by
    have h1 : constKernel (0, 1) ({(0, 0)} : Set (Fin 2 × Fin 2)) = 1 :=
      Measure.dirac_apply_of_mem
        (rfl : ((0, 0) : Fin 2 × Fin 2) ∈ ({(0, 0)} : Set (Fin 2 × Fin 2)))
    rw [h1]
    norm_num
  have hz : 0 < retainedOccupation (markovChainMeasure constKernel diracInit) Set.univ
      ({0} : Set (Fin 2)) := by
    rw [occupation_constChain_zero]
    norm_num
  have hfinite : retainedOccupation (markovChainMeasure constKernel diracInit) Set.univ
      ({0} : Set (Fin 2)) < ⊤ := by
    rw [occupation_constChain_zero]
    norm_num
  have hdenom : 0 < constPi 0 ({0} : Set (Fin 2)) := by
    have h1 : constPi 0 ({0} : Set (Fin 2)) = 1 :=
      Measure.dirac_apply_of_mem (rfl : (0 : Fin 2) ∈ ({0} : Set (Fin 2)))
    rw [h1]
    norm_num
  exact greenRatio_at constKernel diracInit Set.univ MeasurableSet.univ constPi
    hcsd_constChain 0 1 0 hstep hz hfinite hdenom

end DomainsTest.Biology.GreensFunctionRatios
