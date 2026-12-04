/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.StochasticCRNAbsorption

/-!
# Tests for the Foster–Lyapunov absorption criterion

* The pure death network `A → ∅` with rate constant `1`: with the molecule count as level, every
  hypothesis of `hitProb_eq_one_of_drift` holds, so the chain started with `5` molecules reaches
  `0` with probability one, and its path is `0` from some time on.
* The pure birth network `A → 2 A`, whose generator for the count is `x ≥ 0`: no reaction lowers
  the count, and indeed the chain started with one molecule never reaches `0`, so the conclusion
  of the criterion fails there.
-/

open Finset MeasureTheory ProbabilityTheory
open MathlibExt.Biology.Dynamics.ComplexBalanced MathlibExt.Biology.Dynamics.SystemsBiology
  MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
  MathlibExt.Biology.Dynamics.StochasticCRNRegeneration
  Domains.Biology.Dynamics.StochasticCRNAbsorption

/-! ### Pure death -/

-- The network `A → ∅` with one species and one reaction.
def deathNet : ReactionNetwork (Fin 1) (Fin 1) where
  src := fun _ _ => 1
  prod := fun _ _ => 0

theorem one_nonneg' : ∀ r : Fin 1, (0 : ℝ) ≤ (fun _ => 1) r := fun _ => zero_le_one

-- The stochastic mass-action chain of `A → ∅` with rate constant `1`.
noncomputable abbrev deathChain : StochasticCRN (Fin 1) (Fin 1) :=
  massAction deathNet (fun _ => 1) one_nonneg'

theorem deathChain_propensity (x : Fin 1 → ℕ) : deathChain.propensity 0 x = x 0 := by
  change propensity deathNet (fun _ => 1) 0 x = x 0
  simp [propensity, ReactionNetwork.propensity, deathNet]

theorem deathChain_jump (x : Fin 1 → ℕ) : deathChain.jump 0 x 0 = x 0 - 1 := by
  rw [jump_massAction]
  simp [fire, ReactionNetwork.fire, deathNet]

theorem finite_le (n : ℕ) : {x : Fin 1 → ℕ | x 0 ≤ n}.Finite := by
  refine (Fintype.piFinset fun _ : Fin 1 => Finset.range (n + 1)).finite_toSet.subset ?_
  intro x hx
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro s
  obtain rfl : s = 0 := Subsingleton.elim s 0
  have : x 0 ≤ n := hx
  rw [Finset.mem_range]
  omega

/-- From `5` molecules, the pure death chain reaches the empty state with probability one. -/
theorem deathChain_hitProb : hitProb deathChain.jumpPMF 0 ![5] = 1 := by
  refine hitProb_eq_one_of_drift deathChain (fun x => x 0) finite_le (fun x hx => ?_) (m := 0)
    (fun x _ => ?_) _
  · have hx0 : 1 ≤ x 0 := by
      by_contra h
      exact hx (funext fun s => by fin_cases s; simp; omega)
    refine ⟨0, ?_, ?_⟩
    · rw [deathChain_propensity]; exact_mod_cast hx0
    · rw [deathChain_jump]; omega
  · simp only [StochasticCRN.generator, Fin.sum_univ_one, deathChain_propensity, deathChain_jump]
    rcases Nat.eq_zero_or_pos (x 0) with h | h
    · simp [h]
    · rw [Nat.cast_sub h]
      push_cast
      nlinarith

/-- The empty state is absorbing, so the path from `5` molecules is `0` from some time on. -/
example : ∀ᵐ ω ∂deathChain.inputMeasure, ∃ t₀, ∀ t, t₀ ≤ t → deathChain.path ![5] ω t = 0 :=
  ae_exists_forall_path_eq deathChain
    (by simp [StochasticCRN.totalRate, deathChain_propensity]) deathChain_hitProb

/-! ### Pure birth -/

-- The network `A → 2 A`.
def birthNet : ReactionNetwork (Fin 1) (Fin 1) where
  src := fun _ _ => 1
  prod := fun _ _ => 2

-- The stochastic mass-action chain of `A → 2 A` with rate constant `1`.
noncomputable abbrev birthChain : StochasticCRN (Fin 1) (Fin 1) :=
  massAction birthNet (fun _ => 1) one_nonneg'

theorem birthChain_propensity (x : Fin 1 → ℕ) : birthChain.propensity 0 x = x 0 := by
  change propensity birthNet (fun _ => 1) 0 x = x 0
  simp [propensity, ReactionNetwork.propensity, birthNet]

/-- The generator of the count is `x ≥ 0`, and no reaction lowers the count. -/
example (x : Fin 1 → ℕ) : birthChain.generator (fun y => (y 0 : ℝ)) x = x 0 := by
  simp only [StochasticCRN.generator, Fin.sum_univ_one, birthChain_propensity, jump_massAction]
  simp [fire, ReactionNetwork.fire, birthNet]
  rcases Nat.eq_zero_or_pos (x 0) with h | h
  · simp [h]
  · rw [Nat.cast_sub h]
    push_cast
    ring

-- Almost surely every step sends each state into the support of its jump law.
theorem ae_mem_support {σ : Type*} [MeasurableSpace σ] [Countable σ]
    [MeasurableSingletonClass σ] (K : σ → PMF σ) :
    ∀ᵐ ω ∂JumpHold.inputMeasure K, ∀ k y, (ω k).1 y ∈ (K y).support := by
  rw [ae_all_iff]
  intro k
  rw [ae_all_iff]
  intro y
  have hF : Measurable fun ω : ℕ → (σ → σ) × ℝ => (ω k).1 y :=
    (measurable_pi_apply y).comp (measurable_pi_apply k).fst
  have hprob : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hlaw : (JumpHold.inputMeasure K).map (fun ω => (ω k).1 y) = (K y).toMeasure := by
    have h1 : (fun ω : ℕ → (σ → σ) × ℝ => (ω k).1 y) =
        (fun ξ : σ → σ => ξ y) ∘ Prod.fst ∘ fun ω => ω k := rfl
    rw [h1, ← Measure.map_map (measurable_pi_apply y)
        (measurable_fst.comp (measurable_pi_apply k)),
      ← Measure.map_map measurable_fst (measurable_pi_apply k), JumpHold.inputMeasure,
      Measure.infinitePi_map_eval, JumpHold.stepMeasure, Measure.map_fst_prod, measure_univ,
      one_smul, Measure.infinitePi_map_eval]
  rw [ae_iff]
  have hset : {ω : ℕ → (σ → σ) × ℝ | ¬ (ω k).1 y ∈ (K y).support} =
      (fun ω => (ω k).1 y) ⁻¹' (K y).supportᶜ := by ext; simp
  rw [hset, ← Measure.map_apply hF (MeasurableSet.of_discrete).compl, hlaw,
    PMF.toMeasure_apply_eq_zero_iff]
  · exact disjoint_compl_right
  · exact (MeasurableSet.of_discrete).compl

/-- Started with one molecule, the pure birth chain never reaches the empty state: every jump
adds a molecule. So the conclusion of `hitProb_eq_one_of_drift` fails without a reaction that
lowers the count. -/
example : hitProb birthChain.jumpPMF 0 ![1] = 0 := by
  have hsupp : ∀ y : Fin 1 → ℕ, 1 ≤ y 0 → ∀ z ∈ (birthChain.jumpPMF y).support, 1 ≤ z 0 := by
    intro y hy z hz
    have hT : birthChain.totalRate y ≠ 0 := by
      simp only [StochasticCRN.totalRate, Fin.sum_univ_one, birthChain_propensity]
      exact_mod_cast (by omega : y 0 ≠ 0)
    rw [StochasticCRN.jumpPMF, dite_eq_right hT, PMF.mem_support_map_iff] at hz
    obtain ⟨r, -, rfl⟩ := hz
    rw [jump_massAction]
    simp [fire, ReactionNetwork.fire, birthNet]
  simp only [hitProb]
  refine measure_mono_null (t := {ω | ¬ ∀ k y, (ω k).1 y ∈ (birthChain.jumpPMF y).support})
    (fun ω hω hall => ?_) (ae_iff.1 (ae_mem_support birthChain.jumpPMF))
  obtain ⟨n, hn⟩ := hω
  have hpos : ∀ n, 1 ≤ ctmcJumpChain ![1] ω n 0 := by
    intro n
    induction n with
    | zero => simp [ctmcJumpChain]
    | succ n ih => exact hsupp _ ih _ (hall n _)
  have := hpos n
  rw [hn] at this
  simp at this
