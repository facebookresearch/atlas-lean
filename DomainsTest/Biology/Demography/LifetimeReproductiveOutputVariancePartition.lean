/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Demography.LifetimeReproductiveOutputVariancePartition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the within- and between-trajectory variance of lifetime reproductive output

Two reward processes with one living state that dies at its first transition, each the half-half
mixture of the point masses at two paths:

* Within: the reward on the fatal transition is `0` or `2` with probability `1/2` each. The
  trajectory is always the same, so the between-trajectory variance is `0`, and the
  within-trajectory variance is the variance `1` of the reward.
* Between: the individual dies into one of two dead states, with probability `1/2` each, with
  reward `0` on the transition into the first and `2` on the transition into the second. Given the
  trajectory the output is fixed, so the within-trajectory variance is `0`, and the
  between-trajectory variance is `1`.
-/

namespace DomainsTest.Biology.Demography.LifetimeReproductiveOutputVariancePartition

open MeasureTheory ProbabilityTheory Domains.Biology.Demography.LifetimeReproductiveOutput
  Domains.Biology.Demography.LifetimeReproductiveOutputVariancePartition
open scoped ENNReal Matrix

noncomputable section

variable {α : ℕ}

/-! ### Mixtures of two paths absorbed at the first transition -/

-- The path that leaves the living state with reward `r` into the dead state `d` and stays there.
def absorbedPath (d : Fin α) (r : ℝ) : RewardPath 1 α := fun t =>
  if t = 0 then (Sum.inl 0, r) else (Sum.inr d, 0)

open Classical in
-- From a dead state, a path stays there and collects nothing.
theorem dead_tail (P : Matrix (Fin 1 ⊕ Fin α) (Fin 1 ⊕ Fin α) ℝ)
    (q : Matrix (Fin 1 ⊕ Fin α) (Fin 1 ⊕ Fin α) (Measure ℝ))
    (hPdead : ∀ s a, P s (Sum.inr a) = if s = Sum.inr a then 1 else 0)
    (hqdead : ∀ s a, q s (Sum.inr a) = Measure.dirac 0) (d : Fin α) :
    ∀ (m : ℕ) (y : Fin (m + 1) → Fin 1 ⊕ Fin α) (C : Fin m → Set ℝ),
      (∀ t, MeasurableSet (C t)) → y 0 = Sum.inr d →
        ∏ t : Fin m, ENNReal.ofReal (P (y t.succ) (y t.castSucc)) *
          q (y t.succ) (y t.castSucc) (C t) =
            if (∀ t, y t = Sum.inr d) ∧ (∀ t, (0 : ℝ) ∈ C t) then 1 else 0 := by
  intro m
  induction m with
  | zero =>
    intro y C _ hy
    have : ∀ t : Fin 1, y t = Sum.inr d := fun t => by rw [Fin.fin_one_eq_zero t, hy]
    simp [this]
  | succ m ih =>
    intro y C hC hy
    rw [Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero, hy, hPdead, hqdead, Measure.dirac_apply' _ (hC 0)]
    by_cases h1 : y (0 : Fin (m + 1)).succ = Sum.inr d
    · have htail := ih (Fin.tail y) (Fin.tail C) (fun t => hC t.succ) h1
      simp only [Fin.tail] at htail
      simp only [← Fin.succ_castSucc, htail, h1, ite_true, ENNReal.ofReal_one, one_mul]
      by_cases h0 : (0 : ℝ) ∈ C 0
      · simp only [Set.indicator_of_mem h0, Pi.one_apply, one_mul]
        refine if_congr ⟨fun ⟨hy', hC'⟩ => ⟨fun t => Fin.cases hy (fun s => hy' s) t,
          fun t => Fin.cases h0 (fun s => hC' s) t⟩,
          fun ⟨hy', hC'⟩ => ⟨fun s => hy' s.succ, fun s => hC' s.succ⟩⟩ rfl rfl
      · simp only [Set.indicator_of_notMem h0, zero_mul]
        split_ifs with h
        · exact absurd (h.2 0) h0
        · rfl
    · simp only [h1, ite_false, ENNReal.ofReal_zero, zero_mul]
      split_ifs with h
      · exact absurd (h.1 _) h1
      · rfl

-- Which cylinders an absorbed path lies in.
theorem absorbedPath_mem (d : Fin α) (r : ℝ) (m : ℕ) (x : Fin (m + 2) → Fin 1 ⊕ Fin α)
    (B : Fin (m + 1) → Set ℝ) :
    ((∀ t : Fin (m + 2), (absorbedPath d r t.val).1 = x t) ∧
      ∀ t : Fin (m + 1), (absorbedPath d r t.val).2 ∈ B t) ↔
      x 0 = Sum.inl 0 ∧ r ∈ B 0 ∧ (∀ t : Fin (m + 1), x t.succ = Sum.inr d) ∧
        ∀ t : Fin m, (0 : ℝ) ∈ B t.succ := by
  have e0 : absorbedPath d r 0 = (Sum.inl 0, r) := by simp [absorbedPath]
  have e1 : ∀ k : ℕ, absorbedPath d r (k + 1) = (Sum.inr d, 0) := fun k => by
    simp [absorbedPath]
  constructor
  · rintro ⟨hs, hr⟩
    refine ⟨?_, ?_, fun t => ?_, fun t => ?_⟩
    · simpa [e0] using (hs 0).symm
    · simpa [e0] using hr 0
    · have h := hs t.succ
      simp only [Fin.val_succ, e1] at h
      exact h.symm
    · have h := hr t.succ
      simp only [Fin.val_succ, e1] at h
      exact h
  · rintro ⟨h0, h2, h1, h3⟩
    refine ⟨fun t => ?_, fun t => ?_⟩
    · cases t using Fin.cases with
      | zero => simp [e0, h0]
      | succ t => simp [Fin.val_succ, e1, h1 t]
    · cases t using Fin.cases with
      | zero => simpa [e0] using h2
      | succ t => simpa [Fin.val_succ, e1] using h3 t

open Classical in
-- The half-half mixture of the point masses at two absorbed paths has the cylinder probabilities of
-- a reward process whose first transition is the same mixture.
theorem cylinder_mix (P : Matrix (Fin 1 ⊕ Fin α) (Fin 1 ⊕ Fin α) ℝ)
    (q : Matrix (Fin 1 ⊕ Fin α) (Fin 1 ⊕ Fin α) (Measure ℝ))
    (hPdead : ∀ s a, P s (Sum.inr a) = if s = Sum.inr a then 1 else 0)
    (hqdead : ∀ s a, q s (Sum.inr a) = Measure.dirac 0) (dA dB : Fin α) (rA rB : ℝ)
    (hfirst : ∀ y C, MeasurableSet C →
      ENNReal.ofReal (P y (Sum.inl 0)) * q y (Sum.inl 0) C =
        2⁻¹ * (if y = Sum.inr dA ∧ rA ∈ C then 1 else 0) +
          2⁻¹ * (if y = Sum.inr dB ∧ rB ∈ C then 1 else 0))
    (n : ℕ) (x : Fin (n + 1) → Fin 1 ⊕ Fin α) (B : Fin n → Set ℝ)
    (hB : ∀ t, MeasurableSet (B t)) :
    ((2⁻¹ : ℝ≥0∞) • Measure.dirac (absorbedPath dA rA) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (absorbedPath dB rB))
      {ω | (∀ t : Fin (n + 1), (ω t.val).1 = x t) ∧ (∀ t : Fin n, (ω t.val).2 ∈ B t)} =
      (if x 0 = Sum.inl 0 then 1 else 0) *
        ∏ t : Fin n, ENNReal.ofReal (P (x t.succ) (x t.castSucc)) *
          q (x t.succ) (x t.castSucc) (B t) := by
  simp only [add_apply, smul_apply, Measure.dirac_apply, Set.indicator_apply,
    Set.mem_ofPred_eq, Pi.one_apply, smul_eq_mul]
  cases n with
  | zero =>
    have h0 : ∀ (d : Fin α) (r : ℝ), ((∀ t : Fin 1, (absorbedPath d r t.val).1 = x t) ∧
        ∀ t : Fin 0, (absorbedPath d r t.val).2 ∈ B t) ↔ x 0 = Sum.inl 0 := fun d r => by
      simp [Fin.forall_fin_one, absorbedPath, eq_comm]
    simp only [h0, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    by_cases hx : x 0 = Sum.inl 0
    · simp [hx, ENNReal.inv_two_add_inv_two]
    · simp [hx]
  | succ m =>
    rw [Fin.prod_univ_succ]
    simp only [absorbedPath_mem]
    by_cases hx0 : x 0 = Sum.inl 0
    · simp only [hx0, ite_true, one_mul, true_and, Fin.castSucc_zero]
      rw [hfirst _ _ (hB 0)]
      rcases h1 : x (0 : Fin (m + 1)).succ with i | d
      · rw [Fin.fin_one_eq_zero i] at h1
        have hA : ¬∀ t : Fin (m + 1), x t.succ = Sum.inr dA := fun h => by
          rw [h 0] at h1
          exact Sum.inr_ne_inl h1
        have hB' : ¬∀ t : Fin (m + 1), x t.succ = Sum.inr dB := fun h => by
          rw [h 0] at h1
          exact Sum.inr_ne_inl h1
        simp [hA, hB']
      · have htail := dead_tail P q hPdead hqdead d m (Fin.tail x) (Fin.tail B)
          (fun t => hB t.succ) h1
        simp only [Fin.tail] at htail
        simp only [← Fin.succ_castSucc, htail]
        have hiff : ∀ d' : Fin α, (∀ t : Fin (m + 1), x t.succ = Sum.inr d') ↔
            d = d' ∧ ∀ t : Fin (m + 1), x t.succ = Sum.inr d := fun d' => by
          constructor
          · intro h
            have hd : d = d' := by
              have := h 0
              rw [h1] at this
              exact Sum.inr_injective this
            exact ⟨hd, fun t => hd ▸ h t⟩
          · rintro ⟨rfl, h⟩
            exact h
        simp only [hiff dA, hiff dB, Sum.inr.injEq]
        clear hiff htail hfirst
        split_ifs <;> simp_all
    · simp [hx0]

/-! ### Random reward on a fixed trajectory -/

-- One living and one dead state; the living state dies at its first transition.
def P₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks 0 0 1 1

-- The reward on a transition out of the living state is `0` or `2` with probability `1/2` each.
def q₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (Measure ℝ) := fun _ s =>
  match s with
  | Sum.inl _ => (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2
  | Sum.inr _ => Measure.dirac 0

def μ₁ : Fin 1 → Measure (RewardPath 1 1) := fun _ =>
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (absorbedPath 0 0) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (absorbedPath 0 2)

theorem half_dirac_add_half_dirac (a b : ℝ) :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b) :=
  ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

theorem half_dirac_add_half_dirac' {X : Type*} [MeasurableSpace X] (a b : X) :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b) :=
  ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

theorem integral_half_dirac_add_half_dirac (a b : ℝ) (k : ℕ) :
    ∫ r, r ^ k ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b) =
      2⁻¹ * a ^ k + 2⁻¹ * b ^ k := by
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure]
  simp

theorem integral_id_half_dirac_add_half_dirac (a b : ℝ) :
    ∫ r, r ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b) =
      2⁻¹ * a + 2⁻¹ * b := by
  simpa using integral_half_dirac_add_half_dirac a b 1

theorem colStochastic₁ : P₁ ∈ Matrix.colStochastic ℝ (Fin 1 ⊕ Fin 1) := by
  refine Matrix.mem_colStochastic_iff_sum.2 ⟨fun i j => ?_, fun j => ?_⟩
  · rcases i with i | i <;> rcases j with j | j <;> simp [P₁, Subsingleton.elim i j]
  · rcases j with j | j <;> simp [P₁, Fintype.sum_sum_type, Matrix.one_apply,
      Subsingleton.elim j 0]

theorem spectralRadius_zero_lt :
    spectralRadius ℂ ((0 : Matrix (Fin 1) (Fin 1) ℝ).map Complex.ofReal) < 1 := by
  simp [spectrum.spectralRadius_zero]

open Classical in
theorem isRewardProcess₁ : IsRewardProcess P₁ q₁ μ₁ := by
  refine ⟨fun i s => ?_, fun j => half_dirac_add_half_dirac' _ _, fun i a => rfl,
    fun k _ i j => ?_, fun j n x B hB => ?_⟩
  · rcases s with s | s
    · exact half_dirac_add_half_dirac 0 2
    · simp only [q₁]
      infer_instance
  · exact ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))
  · rw [Fin.fin_one_eq_zero j]
    refine cylinder_mix P₁ q₁ (fun s a => ?_) (fun s a => rfl) 0 0 0 2 (fun y C hC => ?_) n x B hB
    · rcases s with s | s <;> simp [P₁, Subsingleton.elim s a]
    · rcases y with y | y
      · simp [P₁]
      · rw [Fin.fin_one_eq_zero y]
        simp [P₁, q₁, Measure.dirac_apply' _ hC, Set.indicator_apply]

-- The within-trajectory variance is the variance `1` of the reward,
example : ∫ ω, Var[lifetimeOutput; μ₁ 0 |
    MeasurableSpace.comap (fun (ω : RewardPath 1 1) (t : ℕ) => (ω t).1) MeasurableSpace.pi] ω
      ∂μ₁ 0 = 1 := by
  have h := lifetime_reproductive_output_variance_partition 1 1 one_pos one_pos 0 1 colStochastic₁
    spectralRadius_zero_lt q₁ μ₁ isRewardProcess₁ 0
  dsimp only at h
  obtain ⟨-, -, -, -, hwithin, -, hformula, -⟩ := h
  rw [hwithin, hformula]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.hadamard, rewardMoments, q₁,
    integral_half_dirac_add_half_dirac, integral_id_half_dirac_add_half_dirac]
  norm_num

-- and the between-trajectory variance is `0`.
example : Var[(μ₁ 0)[lifetimeOutput |
    MeasurableSpace.comap (fun (ω : RewardPath 1 1) (t : ℕ) => (ω t).1) MeasurableSpace.pi];
      μ₁ 0] = 0 := by
  have h := lifetime_reproductive_output_variance_partition 1 1 one_pos one_pos 0 1 colStochastic₁
    spectralRadius_zero_lt q₁ μ₁ isRewardProcess₁ 0
  have hm := lifetime_reproductive_output_moments 1 1 one_pos one_pos 0 1 colStochastic₁
    spectralRadius_zero_lt q₁ μ₁ isRewardProcess₁
  dsimp only at h hm
  obtain ⟨-, -, hbetween, -⟩ := h
  rw [hbetween, hm.2.2.2.1]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.hadamard, rewardMoments, q₁,
    integral_id_half_dirac_add_half_dirac, Function.swap]

/-! ### Random trajectory with fixed rewards -/

-- One living and two dead states; the living state dies into either dead state with probability
-- `1/2`.
def M₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ => 2⁻¹

def P₂ : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ := Matrix.fromBlocks 0 0 M₂ 1

-- The reward is `0` on the transition into the first dead state and `2` on the transition into the
-- second.
def q₂ : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) (Measure ℝ) := fun s' s =>
  match s, s' with
  | Sum.inl _, Sum.inr d => Measure.dirac (if d = 0 then 0 else 2)
  | Sum.inl _, Sum.inl _ => Measure.dirac 0
  | Sum.inr _, _ => Measure.dirac 0

def μ₂ : Fin 1 → Measure (RewardPath 1 2) := fun _ =>
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (absorbedPath 0 0) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (absorbedPath 1 2)

theorem colStochastic₂ : P₂ ∈ Matrix.colStochastic ℝ (Fin 1 ⊕ Fin 2) := by
  refine Matrix.mem_colStochastic_iff_sum.2 ⟨fun i j => ?_, fun j => ?_⟩
  · rcases i with i | i <;> rcases j with j | j
    · simp [P₂]
    · simp [P₂]
    · simp [P₂, M₂]
    · simp only [P₂, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      split_ifs <;> norm_num
  · rcases j with j | j
    · simp [P₂, M₂, Fintype.sum_sum_type]
    · fin_cases j <;> simp [P₂, Fintype.sum_sum_type, Matrix.one_apply]

open Classical in
theorem isRewardProcess₂ : IsRewardProcess P₂ q₂ μ₂ := by
  refine ⟨fun i s => ?_, fun j => half_dirac_add_half_dirac' _ _, fun i a => rfl,
    fun k _ i j => ?_, fun j n x B hB => ?_⟩
  · rcases s with s | s <;> rcases i with i | i <;> simp only [q₂] <;> infer_instance
  · rcases i with i | i <;> simp only [q₂] <;> exact integrable_dirac (by simp)
  · rw [Fin.fin_one_eq_zero j]
    refine cylinder_mix P₂ q₂ (fun s a => ?_) (fun s a => rfl) 0 1 0 2 (fun y C hC => ?_) n x B hB
    · rcases s with s | s <;> simp [P₂, Matrix.one_apply]
    · rcases y with y | y
      · simp [P₂]
      · fin_cases y <;> simp [P₂, M₂, q₂, Measure.dirac_apply' _ hC, Set.indicator_apply,
          ENNReal.ofReal_inv_of_pos]

-- The between-trajectory variance is `1`, the variance of the output `0` or `2`,
example : Var[(μ₂ 0)[lifetimeOutput |
    MeasurableSpace.comap (fun (ω : RewardPath 1 2) (t : ℕ) => (ω t).1) MeasurableSpace.pi];
      μ₂ 0] = 1 := by
  have h := lifetime_reproductive_output_variance_partition 1 2 one_pos two_pos 0 _ colStochastic₂
    spectralRadius_zero_lt q₂ μ₂ isRewardProcess₂ 0
  have hm := lifetime_reproductive_output_moments 1 2 one_pos two_pos 0 _ colStochastic₂
    spectralRadius_zero_lt q₂ μ₂ isRewardProcess₂
  dsimp only at h hm
  obtain ⟨-, -, hbetween, -⟩ := h
  rw [hbetween, hm.2.2.2.1]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.hadamard,
    rewardMoments, q₂, M₂, Function.swap]
  norm_num

-- and the within-trajectory variance is `0`.
example : ∫ ω, Var[lifetimeOutput; μ₂ 0 |
    MeasurableSpace.comap (fun (ω : RewardPath 1 2) (t : ℕ) => (ω t).1) MeasurableSpace.pi] ω
      ∂μ₂ 0 = 0 := by
  have h := lifetime_reproductive_output_variance_partition 1 2 one_pos two_pos 0 _ colStochastic₂
    spectralRadius_zero_lt q₂ μ₂ isRewardProcess₂ 0
  dsimp only at h
  obtain ⟨-, -, -, -, hwithin, -, hformula, -⟩ := h
  rw [hwithin, hformula]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.hadamard,
    rewardMoments, q₂, M₂]
  norm_num

end

end DomainsTest.Biology.Demography.LifetimeReproductiveOutputVariancePartition
