/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SequentialMutants
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for Mittag-Leffler limits of sequential mutant populations

Concrete rates with a flat, a decreasing and a jumping fitness profile; their running maxima,
multiplicities, step and jump constants, mutation and cumulative scales and scale parameters;
Mittag-Leffler Laplace transforms; event rates and successors; cell counts, survival and seeded
clones along explicit step sequences; the approximate model; the Lerch transcendent at
`(0, 1, 1)`; the Laplace step; and ordered small-mutation limits.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion MathlibExt.Probability.Process
open Domains.Biology.CancerGenomics.SequentialMutants

open scoped NNReal

namespace DomainsTest.Biology.CancerGenomics.SequentialMutants

noncomputable section

/-- Rates with `λ_n = 1` for every type. -/
def flat : Rates := ⟨fun _ => 2, fun _ => 1, fun _ => 1 / 2⟩

/-- Rates with `λ_1 = 2` and `λ_n = 0` for `n ≥ 2`. -/
def dec : Rates := ⟨fun n => if n = 1 then 3 else 1, fun _ => 1, fun _ => 1 / 2⟩

/-- Rates with `λ_2 = 3` and `λ_n = 1` for `n ≠ 2`. -/
def jump : Rates := ⟨fun n => if n = 2 then 4 else 2, fun _ => 1, fun _ => 1 / 2⟩

/-- All rates `0`. -/
def still : Rates := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩

theorem netRate_flat (n : ℕ) : netRate flat n = 1 := by
  simp only [netRate, flat]
  norm_num

theorem netRate_dec_one : netRate dec 1 = 2 := by
  simp only [netRate, dec, ↓reduceIte]
  norm_num

theorem netRate_dec_succ {n : ℕ} (hn : 1 ≤ n) : netRate dec (n + 1) = 0 := by
  simp only [netRate, dec, show n + 1 ≠ 1 by omega, ↓reduceIte]
  norm_num

theorem netRate_jump_one : netRate jump 1 = 1 := by
  simp only [netRate, jump]
  norm_num

theorem netRate_jump_two : netRate jump 2 = 3 := by
  simp only [netRate, jump, ↓reduceIte]
  norm_num

theorem runMax_flat (n : ℕ) : runMax flat n = 1 := by
  induction n with
  | zero => exact netRate_flat 1
  | succ n ih => rw [runMax_succ, ih, netRate_flat, max_self]

theorem runMax_dec (n : ℕ) : runMax dec n = 2 := by
  induction n with
  | zero => exact netRate_dec_one
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [runMax_one, netRate_dec_one]
    · rw [runMax_succ, ih, netRate_dec_succ hn]
      norm_num

theorem runMax_jump_one : runMax jump 1 = 1 := by
  rw [runMax_one, netRate_jump_one]

theorem runMax_jump_two : runMax jump 2 = 3 := by
  rw [runMax_succ, runMax_jump_one, netRate_jump_two]
  norm_num

example : netRate jump 2 = 3 ∧ netRate jump 2 ≠ 1 := by
  rw [netRate_jump_two]
  norm_num

example : runMax jump 2 = 3 ∧ runMax jump 2 ≠ runMax jump 1 := by
  rw [runMax_jump_two, runMax_jump_one]
  norm_num

theorem maxCount_flat (n : ℕ) : maxCount flat n = n := by
  induction n with
  | zero => simp [maxCount]
  | succ n ih => rw [maxCount_succ_of_eq flat (by rw [netRate_flat, runMax_flat]), ih]

theorem maxCount_dec_one : maxCount dec 1 = 1 :=
  (maxCount_succ_of_eq dec rfl).trans (by simp [maxCount])

theorem maxCount_jump_one : maxCount jump 1 = 1 :=
  (maxCount_succ_of_eq jump rfl).trans (by simp [maxCount])

theorem maxCount_jump_two : maxCount jump 2 = 1 := by
  apply maxCount_succ_of_gt jump
  rw [runMax_jump_one, show (1 : ℕ) + 1 = 2 from rfl, netRate_jump_two]
  norm_num

example : maxCount flat 3 = 3 ∧ maxCount jump 2 = 1 ∧ maxCount jump 2 ≠ 2 := by
  refine ⟨maxCount_flat 3, maxCount_jump_two, by rw [maxCount_jump_two]; norm_num⟩

example : maxCount dec 2 = 1 :=
  (maxCount_succ_of_lt dec (by rw [netRate_dec_succ le_rfl, runMax_dec]; norm_num)).trans
    maxCount_dec_one

theorem kappa_dec_one : kappa dec 1 = 1 / 2 := by
  unfold kappa
  rw [netRate_dec_succ le_rfl, runMax_dec, ite_eq_left (by norm_num)]
  norm_num

theorem kappa_flat_one : kappa flat 1 = 1 := by
  unfold kappa
  rw [netRate_flat, runMax_flat, ite_eq_right (lt_irrefl 1), ite_eq_left rfl, maxCount_flat]
  norm_num

example : kappa dec 1 ≠ kappa flat 1 := by
  rw [kappa_dec_one, kappa_flat_one]
  norm_num

theorem jump_h1 : jump.β 1 < jump.α 1 := by
  simp only [jump]
  norm_num

example : jumpScale jump 1 = kappa jump 1 ∧ 0 < jumpScale jump 1 := by
  have h := jumpScale_eq_kappa jump jump_h1 le_rfl (by
    rw [runMax_jump_one, show (1 : ℕ) + 1 = 2 from rfl, netRate_jump_two]
    norm_num)
  exact ⟨h, h ▸ kappa_pos jump jump_h1 le_rfl⟩

example : jumpScale jump 1 = π * (4 / 3 : ℝ) ^ (1 / 3 : ℝ) / (4 * sin (π * 1 / 3)) := by
  unfold jumpScale
  rw [show (1 : ℕ) + 1 = 2 from rfl, netRate_jump_two, runMax_jump_one, maxCount_jump_one]
  simp only [jump, ↓reduceIte]
  norm_num

theorem mutationScale_dec_one : mutationScale dec 1 = 2 := by
  unfold mutationScale
  rw [netRate_dec_succ le_rfl, runMax_dec, ite_eq_left (by norm_num)]
  simp only [dec]
  norm_num

example : mutationScale jump 1 = 2 ∧ mutationScale jump 1 ≠ 1 / 2 := by
  have : mutationScale jump 1 = 2 := by
    unfold mutationScale
    rw [show (1 : ℕ) + 1 = 2 from rfl, netRate_jump_two, runMax_jump_one,
      ite_eq_right (by norm_num), maxCount_jump_one]
    simp only [jump]
    norm_num
  rw [this]
  norm_num

example : cumulativeScale dec 1 = 2 := by
  simp only [cumulativeScale, Icc_self, prod_singleton, runMax_dec, mutationScale_dec_one]
  norm_num

theorem scale_dec_one : scale dec 1 = 3 / 2 := by
  rw [scale_one, netRate_dec_one]
  simp only [dec, ↓reduceIte]
  norm_num

example : scale dec 2 = 3 / 8 ∧ scale dec 2 ≠ scale dec 1 := by
  have : scale dec 2 = 3 / 8 := by
    rw [scale_succ dec le_rfl, netRate_dec_succ le_rfl, runMax_dec, ite_eq_left (by norm_num),
      scale_dec_one]
    simp only [dec]
    norm_num
  rw [this, scale_dec_one]
  norm_num

example : mittagLefflerLaplace 1 1 1 = 1 / 2 ∧ mittagLefflerLaplace 1 2 0 = 1 := by
  simp only [mittagLefflerLaplace, rpow_one]
  norm_num

example : IsMittagLeffler (expMeasure 1) 1 1 := by
  simpa using isMittagLeffler_expMeasure (ω := 1) one_pos

example : ¬ IsMittagLeffler (Measure.dirac 0) 1 1 := by
  intro h
  have h1 := h.2 1 zero_le_one
  simp only [integral_dirac, mul_zero, neg_zero, exp_zero, mittagLefflerLaplace, mul_one,
    rpow_one] at h1
  norm_num at h1

example : eventRate flat 2 (0, 1) (initialState 2) = 2 ∧
    eventRate flat 2 (1, 2) (initialState 2) = 0 := by
  simp [eventRate, initialState, flat]

example : eventSucc 2 (2, 1) (initialState 2) 2 = 1 ∧
    eventSucc 2 (2, 2) (initialState 2) = initialState 2 := by
  decide +kernel

example : initialState 2 1 = 1 ∧ initialState 2 0 = 0 ∧ initialState 2 2 = 0 := by
  decide

example : exactMeasure flat 2 Set.univ = 1 := measure_univ

/-- Steps whose jump maps are the identity and whose clocks all equal `1`. -/
def idSteps (N : ℕ) : Steps N := fun _ => (id, 1)

/-- Steps whose first jump map empties every state (clock `1 / 2`), then identity steps. -/
def killSteps (N : ℕ) : Steps N := fun j => if j = 0 then (fun _ => 0, 1 / 2) else (id, 1)

theorem holdRate_still (N : ℕ) (z : Fin (N + 1) → ℕ) :
    EventJumpHold.holdRate (eventRate still N) z = 1 := by
  apply EventJumpHold.holdRate_eq_one_of_totalRate_eq_zero
  simp [EventJumpHold.totalRate, eventRate, still]

theorem ctmcJumpChain_idSteps (N : ℕ) (x : Fin (N + 1) → ℕ) (k : ℕ) :
    ctmcJumpChain x (idSteps N) k = x := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ctmcJumpChain, idSteps, ih]

theorem cellCount_still_idSteps {N n : ℕ} (hn : n ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    cellCount still N n (idSteps N) t = initialState N ⟨n, by omega⟩ := by
  have hq : ∀ z, 0 < EventJumpHold.holdRate (eventRate still N) z := fun z => by
    rw [holdRate_still]
    exact one_pos
  have hT : ∀ k : ℕ, JumpHold.jumpTime (EventJumpHold.holdRate (eventRate still N))
      (initialState N) (idSteps N) k = k := fun k => by
    simp [JumpHold.jumpTime, JumpHold.holdingTime, holdRate_still, idSteps]
  unfold cellCount
  simp only [hn, ↓reduceDIte]
  rw [JumpHold.path_eq_ctmcJumpChain hq (fun j => by simp [idSteps]) (k := ⌊t⌋₊)
    (by rw [hT]; exact Nat.floor_le ht) (by rw [hT]; push_cast; exact Nat.lt_floor_add_one t),
    ctmcJumpChain_idSteps]

example : cellCount still 2 1 (idSteps 2) 5 = 1 ∧ cellCount still 2 2 (idSteps 2) 5 = 0 ∧
    cellCount still 2 3 (idSteps 2) 5 = 0 := by
  refine ⟨?_, ?_, by simp [cellCount]⟩
  · rw [cellCount_still_idSteps (by norm_num) (by norm_num)]
    rfl
  · rw [cellCount_still_idSteps (by norm_num) (by norm_num)]
    rfl

example : idSteps 2 ∈ survivalSet still 2 := by
  intro t ht
  rw [cellCount_still_idSteps (by norm_num) ht]
  decide

example : killSteps 2 ∉ survivalSet still 2 := by
  intro h
  have h1 := h 1 zero_le_one
  have hq : ∀ z, 0 < EventJumpHold.holdRate (eventRate still 2) z := fun z => by
    rw [holdRate_still]
    exact one_pos
  unfold cellCount at h1
  simp only [show (1 : ℕ) ≤ 2 by norm_num, ↓reduceDIte] at h1
  rw [JumpHold.path_eq_ctmcJumpChain hq (fun j => by unfold killSteps; split_ifs <;> norm_num)
    (k := 1) (by norm_num [JumpHold.jumpTime, JumpHold.holdingTime, holdRate_still, killSteps])
    (by simp [JumpHold.jumpTime, JumpHold.holdingTime, holdRate_still, killSteps,
      sum_range_succ])] at h1
  simp [ctmcJumpChain, killSteps] at h1

example : (cloneRates 2 1).α 7 = 2 ∧ (cloneRates 2 1).β 7 = 1 ∧ (cloneRates 2 1).ν 7 = 0 :=
  ⟨rfl, rfl, rfl⟩

theorem seedTime_one (k : ℕ) : seedTime (fun _ => 1) (fun _ => 1) k = k + 1 := by
  have hs : {t : ℝ | 0 ≤ t ∧ PoissonProcess.arrivalTime (fun j (e : ℕ → ℝ) => e j) (k + 1)
      (fun _ => 1) ≤ ∫ s in (0)..t, (1 : ℝ)} = Set.Ici ((k : ℝ) + 1) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, PoissonProcess.arrivalTime, sum_const,
      card_range, nsmul_eq_mul, mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    push_cast
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith, h⟩
  unfold seedTime
  rw [hs, csInf_Ici]

example : seedTime (fun _ => 1) (fun _ => 1) 0 = 1 ∧ seedTime (fun _ => 1) (fun _ => 1) 0 ≠ 0 := by
  rw [seedTime_one]
  norm_num

theorem seededClones_zero (b d : ℝ≥0) (Y : ℕ → Steps 1) (t : ℝ) :
    seededClones (fun _ => 0) b d ((fun _ => 1), Y) t = 0 := by
  unfold seededClones
  have h : ∀ k : ℕ, ¬ PoissonProcess.arrivalTime (fun j (e : ℕ → ℝ) => e j) (k + 1)
      (fun _ => (1 : ℝ)) ≤ 0 := fun k => by
    simp only [PoissonProcess.arrivalTime, sum_const, card_range, nsmul_eq_mul, mul_one, not_le]
    positivity
  simp only [intervalIntegral.integral_zero, h, ↓reduceIte, tsum_zero]

example : seededClones (fun _ => 1) 0 0 ((fun _ => 1), fun _ => idSteps 1) (3 / 2) = 1 := by
  unfold seededClones
  rw [tsum_eq_single 0]
  · simp only [PoissonProcess.arrivalTime, zero_add, range_one, sum_singleton,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    rw [ite_eq_left (by norm_num), seedTime_one, show cloneRates 0 0 = still from rfl,
      cellCount_still_idSteps le_rfl (by norm_num)]
    simp [initialState]
  · intro k hk
    have hk1 : (2 : ℝ) ≤ k + 1 := by
      have : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
      have : (1 : ℝ) ≤ k := by exact_mod_cast this
      linarith
    simp only [PoissonProcess.arrivalTime, sum_const, card_range, nsmul_eq_mul, mul_one,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    push_cast
    rw [ite_eq_right (by linarith)]

example : seedInputMeasure 2 1 Set.univ = 1 := measure_univ

example : seedRate flat 1 2 0 = 1 ∧ seedRate still 1 2 0 = 0 := by
  refine ⟨?_, by simp [seedRate, still]⟩
  rw [seedRate, maxCount_flat, runMax_flat]
  simp only [flat]
  norm_num

example : IsProbabilityMeasure (approxMeasure flat) := by
  have := isProbabilityMeasure_expMeasure (r := netRate flat 1 / flat.α 1)
    (by rw [netRate_flat]; simp only [flat]; norm_num)
  unfold approxMeasure
  infer_instance

/-- An input of the approximate model with `V*_1 = 3`, unit gaps and identity clone steps. -/
def ωA : ApproxInput := (3, fun _ => ((fun _ => 1), fun _ => idSteps 1))

example : approxAmplitude flat 1 ωA = 3 ∧ approxCount flat 1 ωA 0 = 3 := by
  simp [approxAmplitude, approxCount, ωA]

theorem seedRate_still (n : ℕ) (v : ℝ) : seedRate still n v = fun _ => 0 := by
  funext t
  simp [seedRate, still]

example : approxCount still 2 ωA 1 = 0 ∧ approxAmplitude still 2 ωA = 0 := by
  constructor
  · simp only [approxCount, show ¬ (2 ≤ 1) by norm_num, ↓reduceIte, seedRate_still]
    exact seededClones_zero _ _ _ _
  · simp only [approxAmplitude, show (1 : ℕ) ≠ 0 by norm_num, ↓reduceIte, seedRate_still]
    have : (fun t : ℝ => seededClones (fun _ => 0) (still.α (1 + 1)) (still.β (1 + 1)) (ωA.2 1) t /
        (t ^ (maxCount still (1 + 1) - 1) * exp (runMax still (1 + 1) * t))) = fun _ => 0 := by
      funext t
      rw [show ωA.2 1 = ((fun _ => 1), fun _ => idSteps 1) from rfl, seededClones_zero, zero_div]
    rw [this]
    exact tendsto_const_nhds.limUnder_eq

example : lerchPhi 0 1 1 = 1 ∧ lerchPhi 0 1 1 ≠ 0 := by
  have : lerchPhi 0 1 1 = 1 := by
    simp only [lerchPhi, Gamma_one, inv_one, one_mul, sub_self, rpow_zero, zero_mul, sub_zero,
      div_one]
    exact integral_exp_neg_Ioi_zero
  rw [this]
  norm_num

example (θ : ℝ) : laplaceStep dec 1 θ = θ / 4 ∧ laplaceStep flat 1 θ = θ / 2 := by
  constructor
  · unfold laplaceStep
    rw [netRate_dec_succ le_rfl, runMax_dec, ite_eq_left (by norm_num)]
    simp only [dec]
    push_cast
    ring
  · unfold laplaceStep
    rw [netRate_flat, runMax_flat, ite_eq_right (lt_irrefl 1), ite_eq_left rfl, maxCount_flat]
    simp only [flat]
    push_cast
    ring

example : laplaceStep jump 1 1 = 1 / 2 / 3 * lerchPhi (-(4 / 3)) 1 (1 - 1 / 3) := by
  unfold laplaceStep
  rw [show (1 : ℕ) + 1 = 2 from rfl, netRate_jump_two, runMax_jump_one, maxCount_jump_one,
    ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
  simp only [jump, ↓reduceIte]
  norm_num

example : HasOrderedSmallLimit (fun _ => 5) 0 5 :=
  ⟨fun _ _ => 5, rfl, fun _ => rfl, fun k hk hk0 => by omega⟩

example : ¬ HasOrderedSmallLimit (fun _ => 5) 0 4 := by
  rintro ⟨G, hG, h0, -⟩
  have := h0 0
  rw [hG] at this
  norm_num at this

example : HasOrderedSmallLimit (fun ν => (ν 1 : ℝ)) 1 0 := by
  refine ⟨fun k => if k = 0 then fun _ => 0 else fun ν => (ν 1 : ℝ), rfl, fun _ => rfl, ?_⟩
  intro k hk hk1 ν _
  obtain rfl : k = 1 := by omega
  simp only [one_ne_zero, ↓reduceIte, Function.update_self, Nat.sub_self, ↓reduceIte]
  exact ((NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds).trans (by simp)

example : ¬ HasOrderedSmallLimit (fun ν => (ν 1 : ℝ)) 1 1 := by
  rintro ⟨G, hG, h0, hlim⟩
  have h := hlim 1 le_rfl le_rfl (fun _ => 1) (fun i hi hi1 => by omega)
  rw [hG, h0] at h
  simp only [Function.update_self] at h
  have h' : Tendsto (fun v : ℝ≥0 => (v : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    (NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by simp)
  exact one_ne_zero (tendsto_nhds_unique h h')

end

end DomainsTest.Biology.CancerGenomics.SequentialMutants
