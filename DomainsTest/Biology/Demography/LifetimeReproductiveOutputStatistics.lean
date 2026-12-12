/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Demography.LifetimeReproductiveOutputStatistics

/-!
# Tests for the statistics of lifetime reproductive output

One living and one dead state, $U = 0$ and $M = 1$: an individual dies at its first transition and
collects on it a reward with law $\nu$, so its lifetime output has law $\nu$. The law of its path
is the image of $\nu$ under the map sending $r$ to the path that collects $r$ at time $0$ and is
dead afterwards, a reward process for every probability law $\nu$ with finite moments.

* With $\nu$ the point mass at $2$, the variance is $0$, and the skewness clause is vacuous.
* With $\nu$ uniform on $\{0, 2\}$, the mean is $1$, the variance $1$, the coefficient of
  variation and Crow's index $1$, and the skewness $0$.
-/

@[expose] public section

namespace DomainsTest.Biology.Demography.LifetimeReproductiveOutputStatistics

open MeasureTheory ProbabilityTheory Domains.Biology.Demography.LifetimeReproductiveOutput
open WantedExt.Biology.LifetimeReproductiveOutputWanted
open scoped ENNReal

noncomputable section

-- The path that collects `r` at time `0` and is dead afterwards.
@[nolint docBlame]
def pathOf (r : ℝ) : RewardPath 1 1 := fun t => if t = 0 then (Sum.inl 0, r) else (Sum.inr 0, 0)

theorem pathOf_zero (r : ℝ) : pathOf r 0 = (Sum.inl 0, r) := rfl

theorem pathOf_succ (r : ℝ) (t : ℕ) : pathOf r (t + 1) = (Sum.inr 0, 0) := rfl

theorem pathOf_one (r : ℝ) : pathOf r 1 = (Sum.inr 0, 0) := rfl

theorem measurable_pathOf : Measurable pathOf := by
  refine measurable_pi_iff.2 fun t => ?_
  rcases t with _ | t
  · exact measurable_const.prodMk measurable_id
  · exact measurable_const

-- The transition matrix `[0 0; 1 1]`.
@[nolint docBlame]
def P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks 0 0 1 1

-- The reward laws: `ν` on a transition out of the living state, `0` out of the dead one.
@[nolint docBlame]
def q (ν : Measure ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (Measure ℝ) := fun _ s =>
  match s with
  | Sum.inl _ => ν
  | Sum.inr _ => Measure.dirac 0

-- The law of the path from the living state: the image of `ν` under `pathOf`.
@[nolint docBlame]
def μ (ν : Measure ℝ) : Fin 1 → Measure (RewardPath 1 1) := fun _ => ν.map pathOf

theorem eq_inl_or_eq_inr (s : Fin 1 ⊕ Fin 1) : s = Sum.inl 0 ∨ s = Sum.inr 0 := by
  rcases s with i | i
  · exact Or.inl (by rw [Subsingleton.elim i 0])
  · exact Or.inr (by rw [Subsingleton.elim i 0])

-- The cylinder probabilities, by induction on the length.
theorem cylinder (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ)
    (x : Fin (n + 1) → Fin 1 ⊕ Fin 1) (B : Fin n → Set ℝ) :
    ν {r | (∀ t : Fin (n + 1), (pathOf r t.val).1 = x t) ∧
        (∀ t : Fin n, (pathOf r t.val).2 ∈ B t)} =
      (if x 0 = Sum.inl 0 then 1 else 0) *
        ∏ t : Fin n, ENNReal.ofReal (P (x t.succ) (x t.castSucc)) *
          q ν (x t.succ) (x t.castSucc) (B t) := by
  induction n with
  | zero =>
    rcases eq_inl_or_eq_inr (x 0) with h | h
    · simp [pathOf_zero, h]
    · simp [pathOf_zero, h]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, ← mul_assoc]
    rcases n with _ | m
    · -- one transition: the reward of the first transition has law `ν`
      have hset : {r : ℝ | (∀ t : Fin 2, (pathOf r t.val).1 = x t) ∧
          ∀ t : Fin 1, (pathOf r t.val).2 ∈ B t} =
          {r | x 0 = Sum.inl 0 ∧ x 1 = Sum.inr 0 ∧ r ∈ B 0} := by
        ext r
        simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, Fin.forall_fin_one]
        simp [pathOf_zero, pathOf_one, eq_comm, and_assoc]
      rw [hset]
      rcases eq_inl_or_eq_inr (x 0) with h0 | h0 <;>
        rcases eq_inl_or_eq_inr (x 1) with h1 | h1 <;>
        simp [h0, h1, P, q]
    · -- later transitions: the path is dead, and the new factor does not depend on `r`
      have hih := ih (Fin.init x) (Fin.init B)
      simp only [Fin.init, Fin.castSucc_zero, ← Fin.succ_castSucc] at hih
      have hset : {r : ℝ | (∀ t : Fin (m + 3), (pathOf r t.val).1 = x t) ∧
          ∀ t : Fin (m + 2), (pathOf r t.val).2 ∈ B t} =
          {r | (∀ t : Fin (m + 2), (pathOf r t.val).1 = x t.castSucc) ∧
            ∀ t : Fin (m + 1), (pathOf r t.val).2 ∈ B t.castSucc} ∩
          {_r | x (Fin.last (m + 2)) = Sum.inr 0 ∧ (0 : ℝ) ∈ B (Fin.last (m + 1))} := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff,
          Fin.forall_fin_succ' (P := fun t : Fin (m + 3) => (pathOf r t.val).1 = x t),
          Fin.forall_fin_succ' (P := fun t : Fin (m + 2) => (pathOf r t.val).2 ∈ B t),
          Fin.val_castSucc, Fin.val_last, pathOf_succ]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩
          exact ⟨⟨h1, h3⟩, h2.symm, h4⟩
        · rintro ⟨⟨h1, h3⟩, h2, h4⟩
          exact ⟨⟨h1, h2.symm⟩, h3, h4⟩
      -- if the state at time `m + 1` is living, both sides vanish
      have hdead : x (Fin.last (m + 1)).castSucc = Sum.inl 0 →
          ν {r | (∀ t : Fin (m + 2), (pathOf r t.val).1 = x t.castSucc) ∧
            ∀ t : Fin (m + 1), (pathOf r t.val).2 ∈ B t.castSucc} = 0 := fun h => by
        have hempty : {r : ℝ | (∀ t : Fin (m + 2), (pathOf r t.val).1 = x t.castSucc) ∧
            ∀ t : Fin (m + 1), (pathOf r t.val).2 ∈ B t.castSucc} = ∅ := by
          ext r
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hx
          have := hx (Fin.last (m + 1))
          simp [pathOf_succ, h] at this
        rw [hempty, measure_empty]
      rw [hset]
      refine Eq.trans ?_ (congrArg (fun y => y * _) hih)
      rcases eq_inl_or_eq_inr (x (Fin.last (m + 1)).castSucc) with h | h
      · rw [hdead h, zero_mul]
        exact measure_mono_null Set.inter_subset_left (hdead h)
      · by_cases hc : x (Fin.last (m + 2)) = Sum.inr 0 ∧ (0 : ℝ) ∈ B (Fin.last (m + 1))
        · rw [Set.inter_eq_left.2 fun r _ => hc]
          simp [h, hc.1, hc.2, P, q, Fin.succ_last]
        · rw [show {_r : ℝ | x (Fin.last (m + 2)) = Sum.inr 0 ∧ (0 : ℝ) ∈ B (Fin.last (m + 1))} = ∅
            from Set.eq_empty_of_forall_notMem fun r hr => hc hr, Set.inter_empty, measure_empty]
          rcases eq_inl_or_eq_inr (x (Fin.last (m + 2))) with h2 | h2
          · simp [h, h2, P, Fin.succ_last]
          · have h0 : (0 : ℝ) ∉ B (Fin.last (m + 1)) := fun h0 => hc ⟨h2, h0⟩
            simp [h, h2, h0, P, q, Fin.succ_last]

theorem isRewardProcess (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ k : ℕ, 1 ≤ k → Integrable (fun r : ℝ => r ^ k) ν) :
    IsRewardProcess P (q ν) (μ ν) := by
  refine ⟨fun i j => ?_, fun j => ?_, fun i a => rfl, fun k hk i j => hν k hk, ?_⟩
  · cases j <;> simp only [q] <;> infer_instance
  · simp only [μ]
    infer_instance
  · intro j n x B hB
    rw [Fin.fin_one_eq_zero j, μ, Measure.map_apply measurable_pathOf]
    · exact cylinder ν n x B
    · rw [Set.ofPred_and, Set.ofPred_forall, Set.ofPred_forall]
      refine (MeasurableSet.iInter fun t => ?_).inter (MeasurableSet.iInter fun t => ?_)
      · exact (measurable_fst.comp (measurable_pi_apply (t : ℕ))) (measurableSet_singleton (x t))
      · exact (measurable_snd.comp (measurable_pi_apply (t : ℕ))) (hB t)

theorem colStochastic : P ∈ Matrix.colStochastic ℝ (Fin 1 ⊕ Fin 1) := by
  refine Matrix.mem_colStochastic_iff_sum.2 ⟨fun i j => ?_, fun j => ?_⟩
  · rcases i with i | i <;> rcases j with j | j <;> simp [P, Subsingleton.elim i j]
  · rcases j with j | j <;> simp [P, Fintype.sum_sum_type, Matrix.one_apply, Subsingleton.elim j 0]

theorem spectralRadius_lt :
    spectralRadius ℂ ((0 : Matrix (Fin 1) (Fin 1) ℝ).map Complex.ofReal) < 1 := by
  simp [spectrum.spectralRadius_zero]

theorem lifetimeOutput_pathOf (r : ℝ) : lifetimeOutput (pathOf r) = r := by
  rw [lifetimeOutput, tsum_eq_single 0]
  · rfl
  · intro t ht
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    rfl

-- The variance formula of the theorem for the witness of `ν`.
theorem variance_eq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ k : ℕ, 1 ≤ k → Integrable (fun r : ℝ => r ^ k) ν) :
    variance lifetimeOutput (μ ν 0) =
      lifetimeMoments (μ ν) 2 0 - lifetimeMoments (μ ν) 1 0 * lifetimeMoments (μ ν) 1 0 := by
  have h := lifetime_reproductive_output_statistics 1 1 one_pos one_pos 0 1 colStochastic
    spectralRadius_lt (q ν) (μ ν) (isRewardProcess ν hν)
  dsimp only at h
  exact congrFun h.1 0

-- The skewness formula of the theorem for the witness of `ν`, at positive variance.
theorem skewness_eq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ k : ℕ, 1 ≤ k → Integrable (fun r : ℝ => r ^ k) ν)
    (hV : 0 < variance lifetimeOutput (μ ν 0)) :
    (∫ ω, (lifetimeOutput ω - lifetimeMoments (μ ν) 1 0) ^ 3 ∂μ ν 0) /
        Real.rpow (variance lifetimeOutput (μ ν 0)) (3 / 2 : ℝ) =
      (lifetimeMoments (μ ν) 3 0 - 3 * lifetimeMoments (μ ν) 2 0 * lifetimeMoments (μ ν) 1 0 +
        2 * lifetimeMoments (μ ν) 1 0 ^ 3) *
        Real.rpow (variance lifetimeOutput (μ ν 0)) (-3 / 2 : ℝ) := by
  have h := lifetime_reproductive_output_statistics 1 1 one_pos one_pos 0 1 colStochastic
    spectralRadius_lt (q ν) (μ ν) (isRewardProcess ν hν)
  dsimp only at h
  exact h.2.2.2 0 hV

-- With a deterministic reward `2`, the variance is `ρ₂ - ρ₁² = 4 - 4 = 0`.
example : variance lifetimeOutput (μ (Measure.dirac 2) 0) = 0 := by
  have h0 := variance_eq (Measure.dirac 2) fun k _ => integrable_dirac (by simp)
  have hmap : μ (Measure.dirac 2) 0 = Measure.dirac (pathOf 2) := by
    simp [μ, Measure.map_dirac' measurable_pathOf]
  simp only [lifetimeMoments, hmap, integral_dirac, lifetimeOutput_pathOf] at h0
  rw [hmap, h0]
  norm_num

-- The reward uniform on `{0, 2}`.
@[nolint docBlame]
def ν₂ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2

instance : IsProbabilityMeasure ν₂ :=
  ⟨by simp [ν₂, ENNReal.inv_two_add_inv_two]⟩

theorem integrable_ν₂ (k : ℕ) (_ : 1 ≤ k) : Integrable (fun r : ℝ => r ^ k) ν₂ :=
  ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

theorem μ_ν₂ : μ ν₂ 0 = (1 / 2 : ℝ≥0∞) • Measure.dirac (pathOf 0) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (pathOf 2) := by
  rw [μ, ν₂, Measure.map_add _ _ measurable_pathOf, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' measurable_pathOf, Measure.map_dirac' measurable_pathOf]
  all_goals exact measurable_pathOf.aemeasurable

theorem moment_ν₂ (k : ℕ) : lifetimeMoments (μ ν₂) k 0 = (0 ^ k + 2 ^ k) / 2 := by
  rw [lifetimeMoments, μ_ν₂, integral_add_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  · simp [lifetimeOutput_pathOf]
    ring
  · exact (integrable_dirac (by simp)).smul_measure (by simp)
  · exact (integrable_dirac (by simp)).smul_measure (by simp)

-- With the reward uniform on `{0, 2}`: variance `2 - 1 = 1`, coefficient of variation and Crow's
-- index `1`, and skewness `4 - 3 · 2 · 1 + 2 = 0`.
theorem variance_ν₂ : variance lifetimeOutput (μ ν₂ 0) = 1 := by
  rw [variance_eq ν₂ integrable_ν₂, moment_ν₂, moment_ν₂]
  norm_num

example : variance lifetimeOutput (μ ν₂ 0) / (lifetimeMoments (μ ν₂) 1 0) ^ 2 = 1 := by
  rw [variance_ν₂, moment_ν₂]
  norm_num

example : (∫ ω, (lifetimeOutput ω - lifetimeMoments (μ ν₂) 1 0) ^ 3 ∂μ ν₂ 0) /
    Real.rpow (variance lifetimeOutput (μ ν₂ 0)) (3 / 2 : ℝ) = 0 := by
  rw [skewness_eq ν₂ integrable_ν₂ (by rw [variance_ν₂]; norm_num), moment_ν₂, moment_ν₂,
    moment_ν₂]
  norm_num

end

end DomainsTest.Biology.Demography.LifetimeReproductiveOutputStatistics
