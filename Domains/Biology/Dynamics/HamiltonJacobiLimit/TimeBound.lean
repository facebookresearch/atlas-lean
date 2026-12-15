/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.StepFiltration
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHold

/-!
# Occupation times of the jump–hold chain

Draft. With rates at least `1`, the expected sum over jumps before time `t` of `g(Y j) / q(Y j)`
is at most `(t + 1) sup g / c₀`, where `c₀ = ∫ min(E, 1)`: each term is, in conditional mean, at
most `g(Y j) min(H j, 1) / c₀`, and these truncated holding times of the jumps before `t`
add up to at most `t + 1`. No memorylessness is used.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open scoped ENNReal

namespace TimeBound

open StepFiltration

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

theorem measurable_jumpTime_past (q : S → ℝ) (x : S) (j : ℕ) :
    Measurable[past S j] fun ω => JumpHold.jumpTime q x ω j := by
  unfold JumpHold.jumpTime JumpHold.holdingTime
  refine Finset.measurable_sum _ fun k hk => ?_
  have hk' : k < j := Finset.mem_range.mp hk
  exact (measurable_step_past hk').snd.div ((measurable_of_countable q).comp
    (measurable_jumpChain_past x hk'.le))

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
/-- The truncated holding times of the jumps before `t` add up to at most `t + 1`. -/
theorem sum_min_holding_le (q : S → ℝ) (hq : ∀ y, 0 < q y) (x : S)
    {ω : ℕ → (S → S) × ℝ} (hE : ∀ j, 0 ≤ (ω j).2) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    ∑ j ∈ Finset.range n, {ω' : ℕ → (S → S) × ℝ | JumpHold.jumpTime q x ω' j ≤ t}.indicator
      (fun ω' => min (JumpHold.holdingTime q x ω' j) 1) ω ≤ t + 1 := by
  have hH : ∀ j, 0 ≤ JumpHold.holdingTime q x ω j := fun j =>
    div_nonneg (hE j) (hq _).le
  have hmono : Monotone (JumpHold.jumpTime q x ω) := monotone_nat_of_le_succ fun j => by
    simp only [JumpHold.jumpTime, Finset.sum_range_succ]
    exact le_add_of_nonneg_right (hH j)
  -- Induction: the partial sum up to `n` is at most `min (T n) (t + 1)` plus the last term.
  have key : ∀ n, ∑ j ∈ Finset.range n,
      {ω' : ℕ → (S → S) × ℝ | JumpHold.jumpTime q x ω' j ≤ t}.indicator
        (fun ω' => min (JumpHold.holdingTime q x ω' j) 1) ω ≤
        min (JumpHold.jumpTime q x ω n) (t + 1) := by
    intro n
    induction n with
    | zero => simp [JumpHold.jumpTime]; linarith
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hT : JumpHold.jumpTime q x ω (n + 1) =
          JumpHold.jumpTime q x ω n + JumpHold.holdingTime q x ω n := by
        simp [JumpHold.jumpTime, Finset.sum_range_succ]
      by_cases hn : JumpHold.jumpTime q x ω n ≤ t
      · rw [indicator_of_mem (show ω ∈ {ω' | JumpHold.jumpTime q x ω' n ≤ t} from hn)]
        have h1 : min (JumpHold.jumpTime q x ω n) (t + 1) = JumpHold.jumpTime q x ω n :=
          min_eq_left (by linarith)
        rw [h1] at ih
        rw [hT]
        refine le_min ?_ ?_
        · linarith [min_le_left (JumpHold.holdingTime q x ω n) 1]
        · linarith [min_le_right (JumpHold.holdingTime q x ω n) 1]
      · rw [indicator_of_notMem (show ω ∉ {ω' | JumpHold.jumpTime q x ω' n ≤ t} from hn),
          add_zero]
        exact ih.trans (min_le_min_right _ (hmono (Nat.le_succ n)))
  exact (key n).trans (min_le_right _ _)

/-- **Occupation bound.** With rates at least `1`, nonnegative clocks and `0 ≤ g ≤ G₀`,
`c₀ ∑_{j < n} E[1_{alive j, T j ≤ t} g(Y j) / q(Y j)] ≤ G₀ (t + 1)`, `c₀ = ∫ min(E⁺, 1) dν`. -/
theorem occupation_le (ν : Measure ((S → S) × ℝ)) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ e ∂ν, 0 ≤ e.2) (q : S → ℝ) (hq0 : ∀ y, 0 < q y) (x : S)
    {alive : ℕ → Set (ℕ → (S → S) × ℝ)} (halive : ∀ j, MeasurableSet[past S j] (alive j))
    (g : S → ℝ) (hg0 : ∀ y, 0 ≤ g y) (hq : ∀ y, 0 < g y → 1 ≤ q y) {G₀ : ℝ}
    (hgG : ∀ y, g y ≤ G₀) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (∫ e, min (max e.2 0) 1 ∂ν) * ∑ j ∈ Finset.range n,
      ∫ ω in alive j ∩ {ω | JumpHold.jumpTime q x ω j ≤ t},
        g (ctmcJumpChain x ω j) / q (ctmcJumpChain x ω j)
        ∂(Measure.infinitePi fun _ : ℕ => ν) ≤ G₀ * (t + 1) := by
  set μ := Measure.infinitePi fun _ : ℕ => ν
  set B : ℕ → Set (ℕ → (S → S) × ℝ) := fun j => alive j ∩ {ω | JumpHold.jumpTime q x ω j ≤ t}
  have hB : ∀ j, MeasurableSet[past S j] (B j) := fun j =>
    (halive j).inter (measurableSet_le (measurable_jumpTime_past q x j) measurable_const)
  have hBm : ∀ j, MeasurableSet (B j) := fun j => (past_le j) _ (hB j)
  set c₀ := ∫ e, min (max e.2 0) 1 ∂ν
  have hc₀ : ∀ y, c₀ * (g y / q y) ≤ ∫ e, g y * min (max e.2 0 / q y) 1 ∂ν := by
    intro y
    rcases eq_or_lt_of_le (hg0 y) with hgy | hgy
    · rw [← hgy]; simp
    have hqy := hq y hgy
    rw [show c₀ * (g y / q y) = ∫ e, g y * (min (max e.2 0) 1 / q y) ∂ν by
      rw [integral_const_mul, integral_div]; ring]
    refine integral_mono_of_nonneg (Eventually.of_forall fun e => mul_nonneg (hg0 y)
      (div_nonneg (le_min (le_max_right _ _) zero_le_one) (hq0 y).le)) ?_
      (Eventually.of_forall fun e => mul_le_mul_of_nonneg_left ?_ (hg0 y))
    · refine (integrable_const G₀).mono' (by fun_prop) (Eventually.of_forall fun e => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 y)
        (le_min (div_nonneg (le_max_right _ _) (hq0 y).le) zero_le_one))]
      exact (mul_le_of_le_one_right (hg0 y) (min_le_right _ _)).trans (hgG y)
    · rcases le_total (max e.2 0) 1 with h | h
      · rw [min_eq_left h, min_eq_left ((div_le_one (hq0 y)).2 (h.trans hqy))]
      · rw [min_eq_right h]
        exact le_min ((div_le_div_iff_of_pos_right (hq0 y)).2 h)
          ((div_le_one (hq0 y)).2 hqy)
  -- The frozen form of each term.
  have hterm : ∀ j, c₀ * ∫ ω in B j, g (ctmcJumpChain x ω j) / q (ctmcJumpChain x ω j) ∂μ ≤
      ∫ ω in B j, g (ctmcJumpChain x ω j) *
        min (max (ω j).2 0 / q (ctmcJumpChain x ω j)) 1 ∂μ := by
    intro j
    have hfr := setIntegral_step_state ν j (hB j) (measurable_jumpChain_past x le_rfl)
      (φ := fun y e => g y * min (max e.2 0 / q y) 1) (fun y => by fun_prop)
      (w := fun _ => G₀) (integrable_const _) (fun y e => by
        rw [abs_of_nonneg (mul_nonneg (hg0 y)
          (le_min (div_nonneg (le_max_right _ _) (hq0 y).le) zero_le_one))]
        exact (mul_le_of_le_one_right (hg0 y) (min_le_right _ _)).trans (hgG y))
    rw [hfr, ← integral_const_mul]
    have hY : Measurable fun ω : ℕ → (S → S) × ℝ => ctmcJumpChain x ω j :=
      (measurable_jumpChain_past x le_rfl).mono (past_le j) le_rfl
    refine setIntegral_mono_on ?_ ?_ (hBm j) fun ω _ => hc₀ _
    · refine (integrable_const (|c₀| * G₀)).integrableOn.mono' ?_
        (Eventually.of_forall fun ω => ?_)
      · exact ((measurable_of_countable fun y => c₀ * (g y / q y)).comp hY).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_of_nonneg (div_nonneg (hg0 _) (hq0 _).le)]
        rcases eq_or_lt_of_le (hg0 (ctmcJumpChain x ω j)) with hgy | hgy
        · rw [← hgy, zero_div]; exact (hg0 x).trans (hgG x)
        · exact (div_le_self (hg0 _) (hq _ hgy)).trans (hgG _)
    · refine (integrable_const G₀).integrableOn.mono' ?_ (Eventually.of_forall fun ω => ?_)
      · exact ((measurable_of_countable fun y => ∫ e, g y * min (max e.2 0 / q y) 1 ∂ν).comp
          hY).aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        refine (abs_integral_le_integral_abs).trans ?_
        calc ∫ e, |g (ctmcJumpChain x ω j) * min (max e.2 0 / q (ctmcJumpChain x ω j)) 1| ∂ν
            ≤ ∫ _e, G₀ ∂ν := integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (integrable_const _) (Eventually.of_forall fun e => by
                dsimp only
                rw [abs_of_nonneg (mul_nonneg (hg0 _) (le_min (div_nonneg (le_max_right _ _)
                  (hq0 _).le) zero_le_one))]
                exact (mul_le_of_le_one_right (hg0 _) (min_le_right _ _)).trans (hgG _))
          _ = G₀ := by simp
  -- Sum over the jumps.
  have hclock : ∀ᵐ ω ∂μ, ∀ j, 0 ≤ (ω j).2 := by
    rw [ae_all_iff]
    intro j
    have hmap : μ.map (fun ω : ℕ → (S → S) × ℝ => ω j) = ν := Measure.infinitePi_map_eval _ j
    rw [← hmap] at hν
    exact ae_of_ae_map (measurable_pi_apply j).aemeasurable hν
  have hint : ∀ j, Integrable (fun ω => (B j).indicator (fun ω => g (ctmcJumpChain x ω j) *
      min (max (ω j).2 0 / q (ctmcJumpChain x ω j)) 1) ω) μ := by
    intro j
    have hY : Measurable fun ω : ℕ → (S → S) × ℝ => ctmcJumpChain x ω j :=
      (measurable_jumpChain_past x le_rfl).mono (past_le j) le_rfl
    refine ((integrable_const G₀).mono' ?_ (Eventually.of_forall fun ω => ?_)).indicator (hBm j)
    · have hφ2 : Measurable fun p : S × ((S → S) × ℝ) => g p.1 * min (max p.2.2 0 / q p.1) 1 :=
        measurable_from_prod_countable_right fun y => by fun_prop
      exact (hφ2.comp (hY.prodMk (measurable_pi_apply j))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 _) (le_min (div_nonneg
        (le_max_right _ _) (hq0 _).le) zero_le_one))]
      exact (mul_le_of_le_one_right (hg0 _) (min_le_right _ _)).trans (hgG _)
  rw [Finset.mul_sum]
  calc ∑ j ∈ Finset.range n, c₀ * ∫ ω in B j, g (ctmcJumpChain x ω j) /
        q (ctmcJumpChain x ω j) ∂μ
      ≤ ∑ j ∈ Finset.range n, ∫ ω in B j, g (ctmcJumpChain x ω j) *
          min (max (ω j).2 0 / q (ctmcJumpChain x ω j)) 1 ∂μ :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = ∫ ω, ∑ j ∈ Finset.range n, (B j).indicator (fun ω => g (ctmcJumpChain x ω j) *
          min (max (ω j).2 0 / q (ctmcJumpChain x ω j)) 1) ω ∂μ := by
        rw [integral_finsetSum _ fun j _ => hint j]
        exact Finset.sum_congr rfl fun j _ => (integral_indicator (hBm j)).symm
    _ ≤ ∫ _ω, G₀ * (t + 1) ∂μ := by
        refine integral_mono_ae (integrable_finsetSum _ fun j _ => hint j) (integrable_const _) ?_
        filter_upwards [hclock] with ω hω
        have hsum := sum_min_holding_le q hq0 x hω t ht n
        have hG0 : 0 ≤ G₀ := (hg0 x).trans (hgG x)
        calc ∑ j ∈ Finset.range n, (B j).indicator (fun ω => g (ctmcJumpChain x ω j) *
              min (max (ω j).2 0 / q (ctmcJumpChain x ω j)) 1) ω
            ≤ ∑ j ∈ Finset.range n, G₀ *
                {ω' : ℕ → (S → S) × ℝ | JumpHold.jumpTime q x ω' j ≤ t}.indicator
                (fun ω' => min (JumpHold.holdingTime q x ω' j) 1) ω := by
              refine Finset.sum_le_sum fun j _ => ?_
              by_cases hj : ω ∈ B j
              · rw [indicator_of_mem hj, indicator_of_mem hj.2]
                unfold JumpHold.holdingTime
                rw [max_eq_left (hω j)]
                exact mul_le_mul_of_nonneg_right (hgG _) (le_min (div_nonneg (hω j)
                  (hq0 _).le) zero_le_one)
              · rw [indicator_of_notMem hj]
                exact mul_nonneg hG0 (indicator_nonneg (fun ω' _ => le_min (div_nonneg
                  (hω j) (hq0 _).le) zero_le_one) ω)
          _ = G₀ * ∑ j ∈ Finset.range n,
                {ω' : ℕ → (S → S) × ℝ | JumpHold.jumpTime q x ω' j ≤ t}.indicator
                (fun ω' => min (JumpHold.holdingTime q x ω' j) 1) ω := by rw [Finset.mul_sum]
          _ ≤ G₀ * (t + 1) := mul_le_mul_of_nonneg_left hsum hG0
    _ = G₀ * (t + 1) := by simp

end TimeBound

end WantedExt.Biology.HamiltonJacobiLimitWanted
