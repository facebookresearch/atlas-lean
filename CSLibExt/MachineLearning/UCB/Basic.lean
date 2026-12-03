/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.DeterministicPolicy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.List.MinMax
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# The policy UCB(δ)

UCB(δ) (T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Algorithm 3 and equation (7.2))
plays, in each round `t`, an arm maximizing the index
`UCB_i(t - 1, δ) = μ̂_i(t - 1) + √(2 log (1/δ) / T_i(t - 1))`, which is `+∞` when
`T_i(t - 1) = 0`, where `T_i(t - 1)` is the number of times arm `i` was played in the first
`t - 1` rounds and `μ̂_i(t - 1)` the mean of their rewards.

## Main definitions

* `rewardSum i h`: the sum of the rewards of arm `i` in the history `h`.
* `ucbIndex δ h i`: the index of arm `i` after the history `h`, in `EReal`.
* `ucbArm δ h`: the arm UCB(δ) plays after the history `h`, the least maximizer of the index.
* `ucb δ`: UCB(δ) as a policy (`Bandit.Policy`) of the canonical bandit model.

## Conventions

Arms and rounds are counted from `0`, as in `Bandit.History`. The source plays any maximizer of
the index; here ties are broken toward the least index, as for UCB1 (`UCB1.ucb1Arm`).
-/

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit

namespace Cslib.MachineLearning.UCB

variable {k : ℕ}

/-! ### The index and the arm -/

/- The sum of the rewards of the rounds of `h` in which arm `i` is played. -/
def rewardSum {t : ℕ} (i : Fin k) (h : History k t) : ℝ :=
  ∑ s, if (h s).1 = i then (h s).2 else 0

/- The empirical mean `(r_0 + ⋯ + r_{s-1}) / s` of the first `s` entries of a sequence. -/
noncomputable def empMean (r : ℕ → ℝ) (s : ℕ) : ℝ := (∑ m ∈ range s, r m) / s

/- The exploration bonus `√(2 log (1/δ) / s)`. -/
noncomputable def bonus (δ : ℝ) (s : ℕ) : ℝ := √(2 * log (1 / δ) / s)

theorem bonus_nonneg (δ : ℝ) (s : ℕ) : 0 ≤ bonus δ s := Real.sqrt_nonneg _

/- The index of arm `i` after the history `h`: `+∞` if arm `i` has not been played, and otherwise
the mean of its rewards plus `√(2 log (1/δ) / T_i)`, where `T_i` is its number of plays. -/
noncomputable def ucbIndex (δ : ℝ) {t : ℕ} (h : History k t) (i : Fin k) : EReal :=
  if pullCount i h = 0 then ⊤
  else ((rewardSum i h / pullCount i h + bonus δ (pullCount i h) : ℝ) : EReal)

/-- **Arm chosen by UCB(δ).** Let `k ≥ 1` and let `δ` be a real number. Consider a history
`(a_1, x_1, …, a_{t-1}, x_{t-1})` of `t - 1` rounds of a `k`-armed bandit, `t ≥ 1`, let
`T_i(t - 1)` be the pull count (`pullCount`) of arm `i` in it and, when `T_i(t - 1) ≥ 1`, let
`μ̂_i(t - 1) = (1 / T_i(t - 1)) ∑_{s ≤ t - 1, a_s = i} x_s` be the empirical mean of the rewards of
arm `i`. The UCB index of arm `i` is the element of `ℝ ∪ {+∞}` given by
`UCB_i(t - 1, δ) = +∞` if `T_i(t - 1) = 0`, and
`UCB_i(t - 1, δ) = μ̂_i(t - 1) + √(2 log (1/δ) / T_i(t - 1))` otherwise, where `1/δ = 0` for
`δ = 0`, `log` is the real logarithm and `√` the real square root. The arm chosen by UCB(δ) after
this history is the least arm `i ∈ {1, …, k}` at which `UCB_i(t - 1, δ)` is largest.

The source takes `δ ∈ (0, 1]`, a special case, for which `log (1/δ) ≥ 0`. It chooses an arm that
maximizes the index and does not say how ties are broken; the least such arm is taken here, as for
UCB1 with least-index tie-breaking (`UCB1.ucb1Arm`).

In Lean, applied to the history `h : History k t` of the first `t` rounds, `ucbArm δ h` chooses
the arm of round `t + 1`, maximizing `UCB_i(t, δ)`: the source's round `t` is the Lean `t + 1`. The
arms are `Fin k`, the source's arm `i` being `i - 1`, so that the least maximizer is the first
maximizer in the list `0, 1, …, k - 1`. The index is valued in `EReal`, `⊤` being `+∞`, and is
never `⊥`; `log` is `Real.log`, `√` is `Real.sqrt`, and `1/0 = 0` is Lean's convention. -/
noncomputable def ucbArm [NeZero k] (δ : ℝ) {t : ℕ} (h : History k t) : Fin k :=
  ((List.finRange k).argmax fun i ↦
    if pullCount i h = 0 then (⊤ : EReal)
    else (((∑ s, if (h s).1 = i then (h s).2 else 0) / pullCount i h +
      √(2 * Real.log (1 / δ) / pullCount i h) : ℝ) : EReal)).getD 0

theorem ucbArm_eq [NeZero k] (δ : ℝ) {t : ℕ} (h : History k t) :
    ucbArm δ h = ((List.finRange k).argmax (ucbIndex δ h)).getD 0 := rfl

theorem ucbIndex_le_ucbArm [NeZero k] (δ : ℝ) {t : ℕ} (h : History k t) (i : Fin k) :
    ucbIndex δ h i ≤ ucbIndex δ h (ucbArm δ h) := by
  obtain ⟨m, hm⟩ : ∃ m, (List.finRange k).argmax (ucbIndex δ h) = some m := by
    refine Option.ne_none_iff_exists'.mp fun h' ↦ ?_
    rw [List.argmax_eq_none, List.finRange_eq_nil_iff] at h'
    exact NeZero.ne k h'
  rw [ucbArm_eq, hm, Option.getD_some]
  exact List.le_of_mem_argmax (List.mem_finRange i) hm

/-! ### Measurability -/

theorem measurable_rewardSum {t : ℕ} (i : Fin k) :
    Measurable (rewardSum i : History k t → ℝ) :=
  Finset.measurable_sum _ fun s _ ↦ Measurable.ite
    ((measurable_pi_apply s).fst (measurableSet_singleton i))
    ((measurable_pi_apply s).snd) measurable_const

theorem measurable_ucbIndex (δ : ℝ) {t : ℕ} (i : Fin k) :
    Measurable fun h : History k t ↦ ucbIndex δ h i := by
  have hc : Measurable fun h : History k t ↦ (pullCount i h : ℝ) :=
    (measurable_of_countable Nat.cast).comp (measurable_pullCount i)
  have hb : Measurable fun h : History k t ↦ bonus δ (pullCount i h) :=
    (measurable_of_countable (bonus δ)).comp (measurable_pullCount i)
  refine Measurable.ite ?_ measurable_const
    (measurable_coe_real_ereal.comp (((measurable_rewardSum i).div hc).add hb))
  exact (measurable_pullCount i) (measurableSet_singleton 0)

/-- **The arm chosen by UCB(δ) is measurable.** Let `k ≥ 1`, let `δ` be a real number and let
`t ≥ 1`. The arm chosen by UCB(δ) (`ucbArm`) after a history of `t - 1` rounds is a measurable
function of the history, for the σ-algebra of the histories (`History`) and the discrete σ-algebra
on the arms.

The source takes `δ ∈ (0, 1]`, a special case. In Lean, `measurable_ucbArm δ t` is about the
histories of the first `t` rounds, after which UCB(δ) chooses the arm of round `t + 1`, maximizing
`UCB_i(t, δ)`: the source's round `t` is the Lean `t + 1`. -/
theorem measurable_ucbArm [NeZero k] (δ : ℝ) (t : ℕ) :
    Measurable (ucbArm δ : History k t → Fin k) := by
  refine measurable_to_countable' fun m ↦ ?_
  have hne : ∀ h : History k t, ∃ m, (List.finRange k).argmax (ucbIndex δ h) = some m :=
    fun h ↦ Option.ne_none_iff_exists'.mp fun h' ↦ by
      rw [List.argmax_eq_none, List.finRange_eq_nil_iff] at h'
      exact NeZero.ne k h'
  have hset : (ucbArm δ : History k t → Fin k) ⁻¹' {m} =
      {h | (∀ a : Fin k, ucbIndex δ h a ≤ ucbIndex δ h m) ∧
        ∀ a : Fin k, ucbIndex δ h m ≤ ucbIndex δ h a →
          (List.finRange k).idxOf m ≤ (List.finRange k).idxOf a} := by
    ext h
    obtain ⟨m', hm'⟩ := hne h
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ucbArm_eq, hm', Option.getD_some,
      Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      obtain ⟨-, h1, h2⟩ := List.argmax_eq_some_iff.mp hm'
      exact ⟨fun a ↦ h1 a (List.mem_finRange a), fun a ha ↦ h2 a (List.mem_finRange a) ha⟩
    · rintro ⟨h1, h2⟩
      have := List.argmax_eq_some_iff.mpr ⟨List.mem_finRange m, fun a _ ↦ h1 a,
        fun a _ ha ↦ h2 a ha⟩
      rw [hm'] at this
      exact Option.some_injective _ this
  rw [hset]
  refine measurableSet_setOfPred.mpr (Measurable.and (Measurable.forall fun a ↦ ?_)
    (Measurable.forall fun a ↦ Measurable.imp ?_ measurable_const))
  · exact measurableSet_setOfPred.mp
      (measurableSet_le (measurable_ucbIndex δ a) (measurable_ucbIndex δ m))
  · exact measurableSet_setOfPred.mp
      (measurableSet_le (measurable_ucbIndex δ m) (measurable_ucbIndex δ a))

/-! ### The policy -/

/-- **The policy UCB(δ).** Let `k ≥ 1` and let `δ` be a real number. The policy UCB(δ) for `k`
arms is the policy (`Policy`) `π = (π_t)_{t ≥ 1}` for which `π_t` maps a history `h` of `t - 1`
rounds to the probability measure on the arms that puts mass `1` on the arm chosen by UCB(δ)
(`ucbArm`) after `h`.

Each `π_t` is a probability kernel, as the arm chosen is a measurable function of the history
(`measurable_ucbArm`). The source takes `δ ∈ (0, 1]`, a special case. In Lean, rounds are counted
from `0`: the kernel `(ucb δ).kernel t` maps a history `h` of `t` rounds to the point mass at
`ucbArm δ h`, a probability measure (`IsProbabilityMeasure`), and it is the source's
`π_{t+1}`. -/
noncomputable def ucb [NeZero k] (δ : ℝ) : Policy k where
  kernel t := Kernel.deterministic (ucbArm δ) (measurable_ucbArm δ t)
  isMarkovKernel_kernel t := Kernel.isMarkovKernel_deterministic (measurable_ucbArm δ t)

theorem ucb_kernel [NeZero k] (δ : ℝ) (t : ℕ) :
    (ucb (k := k) δ).kernel t = Kernel.deterministic (ucbArm δ) (measurable_ucbArm δ t) := rfl

/-! ### UCB(δ) on reward stacks -/

theorem rewardSum_snoc {t : ℕ} (i : Fin k) (h : History k t) (a : Fin k) (r : ℝ) :
    rewardSum i (Fin.snoc h (a, r) : History k (t + 1)) =
      rewardSum i h + if a = i then r else 0 := by
  rw [rewardSum, rewardSum, Fin.sum_univ_castSucc]
  simp

/- On the stacks `x`, the sum of the rewards of arm `i` in the history of a deterministic policy is
the sum of the first `T_i` entries of arm `i`'s stack. -/
theorem rewardSum_detRun (f : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ) (i : Fin k) :
    ∀ n, rewardSum i (detRun f x n) = ∑ m ∈ range (pullCount i (detRun f x n)), x m i
  | 0 => by simp [rewardSum, pullCount]
  | n + 1 => by
    rw [detRun_succ, rewardSum_snoc, pullCount_snoc, rewardSum_detRun f x i n]
    by_cases ha : f n (detRun f x n) = i
    · simp only [ha, ↓reduceIte, sum_range_succ]
    · simp only [ha, ↓reduceIte, add_zero]

/- On the stacks `x`, the index of arm `i` in the history of a deterministic policy, in terms of
the mean of the first `T_i` entries of arm `i`'s stack. -/
theorem ucbIndex_detRun (δ : ℝ) (f : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ) (n : ℕ)
    (i : Fin k) : ucbIndex δ (detRun f x n) i =
      if pullCount i (detRun f x n) = 0 then ⊤
      else ((empMean (fun m ↦ x m i) (pullCount i (detRun f x n)) +
        bonus δ (pullCount i (detRun f x n)) : ℝ) : EReal) := by
  rw [ucbIndex, rewardSum_detRun]
  rfl

end Cslib.MachineLearning.UCB
