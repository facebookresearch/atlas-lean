/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.LowRankMDP
public import MathlibExt.Probability.ProbabilityMassFunction.Expectation
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Low-rank structure alone does not bound the number of episodes

Proposition 5 of Agarwal, Kakade, Krishnamurthy and Sun: let `M ≥ 1` and `2 n ≤ M`. For every
algorithm that collects `n` episodes and draws the policy it outputs from a probability mass
function on the policies, given its observations, some low-rank MDP of dimension `2` and horizon
`2`, with `M` states at stage `1`, makes that policy at least `1/8`-suboptimal with probability at
least `1/8`. So without finite classes that contain the embeddings (`IsLowRankRealizable`), the
number of episodes that an algorithm needs grows with the number of states.

The processes of the construction have finitely many states. A two-stage episodic process is given
by the probability mass functions `P₀` of the state `x₁` of stage `1`, reached from the starting
state with the single action of time `0`, and `P₁ x₁ a₁` of the state `x₂` of stage `2`; the
kernels of the process, as `IsLowRankMDP` takes them, are those of these laws
(`Kernel.ofFunOfCountable`). The statement uses, without pages of their own:

* `twoStageHistoryLaw P₀ P₁ act k`, the law of the observations `(x₁, a₁, x₂)` of `k` episodes of
  an algorithm that draws the action `a₁` of episode `k + 1` from `act k hist x₁`, given the
  observations `hist` of the first `k` episodes and the current state `x₁`;
* `twoStageValue P₀ P₁ R π`, the expected reward `R(x₂)` when the policy `π` is executed, an
  integral that on a space with measurable singletons is the mean of an integrable `R`;
* `LowRankLowerBound.State M` and `LowRankLowerBound.reward M`, the `M + 3` states and the reward of
  the construction.

## Main results

* `exists_lowRankMDP_suboptimal`: the lower bound.

## Implementation notes

An algorithm is given by the law of each of its actions, given all its earlier observations, which
include its earlier actions, and by a probability mass function on the policies, the law of the
policy it outputs given all its observations. An algorithm that randomizes its actions in any other
way gives the observations the law that the conditional laws of its actions give them, since it
sees its own actions; these are probability mass functions, as the actions are Boolean. The output
is covered when its conditional law given the observations is a probability mass function, which
holds whenever the output takes countably many values given the observations, in particular for
every algorithm that outputs a deterministic policy, as `State M → Bool` is finite.

The proof follows the source's. Stage `0` moves to a state `mid j` uniformly at random, and for a
vector `v` of good actions the action `v j` at `mid j` leads to `good`, worth `1`, and the other one
to `bad`, worth `0`. The observations do not depend on `v j` unless they visit `mid j`, which `n`
episodes miss with probability `(1 - 1/M)^n ≥ 1/2`; pairing `v` with `v` flipped at `j` shows that
the expected suboptimality of the output, averaged over `v`, is at least `1/4`, so it is at least
`1/4` for some `v`, and a suboptimality with values in `[0, 1]` and expectation at least `1/4` is at
least `1/8` with probability at least `1/8`.

## References

* A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and
  Representation Learning of Low Rank MDPs*, NeurIPS 2020, arXiv:2006.10814v2, Section 2 and
  Proposition 5 in Appendix A.2, with its proof.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

/-! ### Two-stage interaction -/

section TwoStage

variable {S A : Type*}

-- The law of the observations of `k` episodes of an algorithm in a two-stage episodic MDP whose
-- state `x₁` of stage `1` has law `P₀` and whose state `x₂` of stage `2` has law `P₁ x₁ a₁`: in
-- episode `k + 1` the algorithm draws `a₁` from `act k hist x₁`, given the observations `hist` of
-- the first `k` episodes, and the episode adds the observation `(x₁, a₁, x₂)`.
noncomputable def twoStageHistoryLaw (P₀ : PMF S) (P₁ : S → A → PMF S)
    (act : (k : ℕ) → (Fin k → S × A × S) → S → PMF A) : (k : ℕ) → PMF (Fin k → S × A × S)
  | 0 => PMF.pure Fin.elim0
  | k + 1 => (twoStageHistoryLaw P₀ P₁ act k).bind fun hist =>
      P₀.bind fun x₁ => (act k hist x₁).bind fun a =>
        (P₁ x₁ a).map fun x₂ => Fin.snoc (α := fun _ => S × A × S) hist (x₁, a, x₂)

-- The value of a policy `π`, which gives the law `π x` of the action in each state `x`, in a
-- two-stage episodic MDP with reward `R` on the final state: the expectation `PMF.expect` of
-- `R(x₂)` when `x₁ ∼ P₀`, `a₁ ∼ π x₁` and `x₂ ∼ P₁ x₁ a₁`, the integral of `R` against the law `q`
-- of `x₂`. Singletons being measurable, it is the mean `∑' x₂, q x₂ * R x₂` whenever `R` is
-- integrable against `q` (`PMF.expect_eq_tsum`), and `0` otherwise.
noncomputable def twoStageValue [MeasurableSpace S] [MeasurableSingletonClass S] (P₀ : PMF S)
    (P₁ : S → A → PMF S)
    (R : S → ℝ) (π : S → PMF A) : ℝ :=
  (P₀.bind fun x₁ => (π x₁).bind fun a => P₁ x₁ a).expect R

-- The expectation of `f` under a bind, as iterated sums.
private theorem tsum_bind_mul {α β : Type*} (p : PMF α) (g : α → PMF β) (f : β → ℝ≥0∞) :
    ∑' b, p.bind g b * f b = ∑' a, p a * ∑' b, g a b * f b := by
  have h : ∀ b, p.bind g b * f b = ∑' a, p a * (g a b * f b) := fun b => by
    rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun a => mul_assoc _ _ _
  simp_rw [h]
  rw [tsum_comm]
  exact tsum_congr fun a => ENNReal.tsum_mul_left

-- One more episode: the expectation of `f` under the law of `k + 1` episodes.
theorem tsum_twoStageHistoryLaw_succ (P₀ : PMF S) (P₁ : S → A → PMF S)
    (act : (k : ℕ) → (Fin k → S × A × S) → S → PMF A) (k : ℕ)
    (f : (Fin (k + 1) → S × A × S) → ℝ≥0∞) :
    ∑' h, twoStageHistoryLaw P₀ P₁ act (k + 1) h * f h =
      ∑' hist, twoStageHistoryLaw P₀ P₁ act k hist * ∑' x₁, P₀ x₁ * ∑' a, act k hist x₁ a *
        ∑' x₂, P₁ x₁ a x₂ * f (Fin.snoc (α := fun _ => S × A × S) hist (x₁, a, x₂)) := by
  rw [twoStageHistoryLaw, tsum_bind_mul]
  refine tsum_congr fun hist => congrArg _ ?_
  rw [tsum_bind_mul]
  refine tsum_congr fun x₁ => congrArg _ ?_
  rw [tsum_bind_mul]
  refine tsum_congr fun a => congrArg _ ?_
  exact PMF.expectENN_map (P₁ x₁ a) _ _

-- The laws of the data under two transition laws at stage `1` that agree off a set `Z` of states
-- give the same expectation to every function that vanishes on the histories visiting `Z`.
theorem tsum_twoStageHistoryLaw_congr (P₀ : PMF S) {P₁ P₁' : S → A → PMF S}
    (act : (k : ℕ) → (Fin k → S × A × S) → S → PMF A) {Z : Set S}
    (hP : ∀ x, x ∉ Z → P₁ x = P₁' x) :
    ∀ (k : ℕ) (f : (Fin k → S × A × S) → ℝ≥0∞), (∀ hist, (∃ i, (hist i).1 ∈ Z) → f hist = 0) →
      ∑' hist, twoStageHistoryLaw P₀ P₁ act k hist * f hist =
        ∑' hist, twoStageHistoryLaw P₀ P₁' act k hist * f hist
  | 0, f, _ => rfl
  | k + 1, f, hf => by
    rw [tsum_twoStageHistoryLaw_succ, tsum_twoStageHistoryLaw_succ]
    set g : (Fin k → S × A × S) → ℝ≥0∞ := fun hist => ∑' x₁, P₀ x₁ * ∑' a, act k hist x₁ a *
      ∑' x₂, P₁ x₁ a x₂ * f (Fin.snoc (α := fun _ => S × A × S) hist (x₁, a, x₂)) with hg
    have hfz : ∀ hist x₁ a x₂, x₁ ∈ Z →
        f (Fin.snoc (α := fun _ => S × A × S) hist (x₁, a, x₂)) = 0 := fun hist x₁ a x₂ hx =>
      hf _ ⟨Fin.last k, by simpa using hx⟩
    have hgg : ∀ hist, (∑' x₁, P₀ x₁ * ∑' a, act k hist x₁ a *
        ∑' x₂, P₁' x₁ a x₂ * f (Fin.snoc (α := fun _ => S × A × S) hist (x₁, a, x₂))) =
          g hist := fun hist => by
      refine tsum_congr fun x₁ => ?_
      by_cases hx : x₁ ∈ Z
      · simp [hfz hist x₁ _ _ hx]
      · rw [hP x₁ hx]
    simp_rw [hgg]
    refine tsum_twoStageHistoryLaw_congr P₀ act hP k g fun hist ⟨i, hi⟩ => ?_
    refine tsum_eq_zero_iff.2 fun x₁ => ?_
    have : ∀ a x₂, f (Fin.snoc (α := fun _ => S × A × S) hist (x₁, a, x₂)) = 0 := fun a x₂ =>
      hf _ ⟨i.castSucc, by simpa using hi⟩
    simp [this]

-- The probability that `k` episodes avoid a set `Z` of states at stage `1` is `P₀(Zᶜ)^k`.
theorem tsum_twoStageHistoryLaw_avoid (P₀ : PMF S) (P₁ : S → A → PMF S)
    (act : (k : ℕ) → (Fin k → S × A × S) → S → PMF A) (Z : Set S) [DecidablePred (· ∈ Z)] :
    ∀ k : ℕ, ∑' hist, twoStageHistoryLaw P₀ P₁ act k hist *
        (if ∀ i, (hist i).1 ∉ Z then 1 else 0) = P₀.toOuterMeasure Zᶜ ^ k
  | 0 => by
    simp only [IsEmpty.forall_iff, ite_true, mul_one, pow_zero]
    exact PMF.tsum_coe _
  | k + 1 => by
    rw [tsum_twoStageHistoryLaw_succ, pow_succ, ← tsum_twoStageHistoryLaw_avoid P₀ P₁ act Z k,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun hist => ?_
    rw [mul_assoc]
    refine congrArg _ ?_
    have hsplit : ∀ x₁ a x₂, (if ∀ i, (Fin.snoc (α := fun _ => S × A × S) hist (x₁, a, x₂) i).1 ∉ Z
        then (1 : ℝ≥0∞) else 0) =
          (if ∀ i, (hist i).1 ∉ Z then 1 else 0) * (if x₁ ∉ Z then 1 else 0) :=
      fun x₁ a x₂ => by
        simp only [Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]
        by_cases h1 : ∀ i, (hist i).1 ∉ Z <;> by_cases h2 : x₁ ∉ Z <;> simp [h1, h2]
    simp_rw [hsplit]
    rw [PMF.toOuterMeasure_apply]
    calc ∑' x₁, P₀ x₁ * ∑' a, act k hist x₁ a * ∑' x₂, P₁ x₁ a x₂ *
          ((if ∀ i, (hist i).1 ∉ Z then 1 else 0) * (if x₁ ∉ Z then 1 else 0))
        = ∑' x₁, (if ∀ i, (hist i).1 ∉ Z then 1 else 0) * Zᶜ.indicator P₀ x₁ := by
          refine tsum_congr fun x₁ => ?_
          simp_rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          by_cases h1 : ∀ i, (hist i).1 ∉ Z <;> by_cases h2 : x₁ ∈ Z <;>
            simp [h1, h2, PMF.tsum_coe]
      _ = _ := ENNReal.tsum_mul_left

end TwoStage

/-! ### The construction -/

namespace LowRankLowerBound

-- The states of the construction: the start, the `M` states `mid j` of stage `1`, and a good and a
-- bad state of stage `2`.
inductive State (M : ℕ) : Type where
  | start : State M
  | mid : Fin M → State M
  | good : State M
  | bad : State M
  deriving DecidableEq

namespace State

variable {M : ℕ}

-- `State M` is in bijection with `Fin M ⊕ Fin 3`.
def equivSum : State M ≃ Fin M ⊕ Fin 3 where
  toFun
    | start => .inr 0
    | mid j => .inl j
    | good => .inr 1
    | bad => .inr 2
  invFun
    | .inl j => mid j
    | .inr i => ![start, good, bad] i
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with j | i
    · rfl
    · fin_cases i <;> rfl

instance : Fintype (State M) := Fintype.ofEquiv _ equivSum.symm

instance : MeasurableSpace (State M) := ⊤

instance : DiscreteMeasurableSpace (State M) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem mid_injective : Function.Injective (mid : Fin M → State M) :=
  fun _ _ h => by cases h; rfl

end State

open State

-- The reward: `1` at `good` and `0` elsewhere.
def reward (M : ℕ) : State M → ℝ := fun x => if x = good then 1 else 0

variable {M : ℕ}

-- The law of the state of stage `1`: uniform on the states `mid j`.
private noncomputable def init (M : ℕ) [NeZero M] : PMF (State M) :=
  (PMF.uniformFintype (Fin M)).map mid

-- Whether `(x, a)` is a pair `(mid j, v j)`, whose action leads to `good`.
private def IsGoodPair (v : Fin M → Bool) : State M → Bool → Bool
  | mid j, a => a == v j
  | _, _ => false

-- The transitions of stage `1` with good actions `v`: from `mid j` the action `v j` leads to
-- `good` and the other action to `bad`; every other pair leads to `bad`.
private noncomputable def step (v : Fin M → Bool) (x : State M) (a : Bool) :
    PMF (State M) :=
  PMF.pure (if IsGoodPair v x a then good else bad)

-- The transition laws of both stages.
private noncomputable def law (M : ℕ) [NeZero M] (v : Fin M → Bool) :
    Fin 2 → State M × Bool → PMF (State M) :=
  ![fun _ => init M, fun xa => step v xa.1 xa.2]

-- The probability of `good` under a policy `π`: `M⁻¹ ∑ j, π(mid j)(v j)`.
private theorem good_eq (M : ℕ) [NeZero M] (v : Fin M → Bool) (π : State M → PMF Bool) :
    ((init M).bind fun x₁ => (π x₁).bind fun a => step v x₁ a) good =
      (M : ℝ≥0∞)⁻¹ * ∑ j, π (mid j) (v j) := by
  rw [PMF.bind_apply]
  have h : ∑' x₁, ((PMF.uniformFintype (Fin M)).map mid) x₁ *
        ((π x₁).bind fun a => step v x₁ a) good =
      ∑' j, PMF.uniformFintype (Fin M) j * ((π (mid j)).bind fun a => step v (mid j) a) good :=
    PMF.expectENN_map (PMF.uniformFintype (Fin M)) mid
      (fun x₁ => ((π x₁).bind fun a => step v x₁ a) good)
  simp only [init] at h ⊢
  rw [h, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PMF.uniformFintype_apply, Fintype.card_fin, PMF.bind_apply, tsum_bool]
  cases hv : v j <;> simp [step, IsGoodPair, hv, PMF.pure_apply]

-- The kernels of the transition laws `law M v` form a low-rank MDP of dimension `2`.
private theorem isLowRankMDP_law (M : ℕ) [NeZero M] (v : Fin M → Bool) :
    IsLowRankMDP (fun h => Kernel.ofFunOfCountable fun xa => (law M v h xa).toMeasure)
      2 := by
  intro h
  have hk : ∀ xa, (Kernel.ofFunOfCountable fun xa => (law M v h xa).toMeasure) xa =
      (law M v h xa).toMeasure := fun _ => rfl
  refine ⟨fun xa => by rw [hk]; infer_instance, ?_⟩
  fin_cases h
  · refine ⟨fun _ => EuclideanSpace.single 0 1,
      fun _ => (init M).toMeasure.toSignedMeasure, fun xa B hB => ?_, fun _ => by simp,
      integratedNormalization_of_isProbabilityMeasure fun _ => (init M).toMeasure⟩
    simp [Kernel.ofFunOfCountable, law, Measure.toSignedMeasure_apply_measurable hB]
  · let φ : State M × Bool → EuclideanSpace ℝ (Fin 2) := fun xa =>
      if IsGoodPair v xa.1 xa.2 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1
    let ν : Fin 2 → Measure (State M) := fun i =>
      Measure.dirac (if i = 0 then good else bad)
    refine ⟨φ, fun i => (ν i).toSignedMeasure, fun xa B hB => ?_, fun xa => ?_,
      integratedNormalization_of_isProbabilityMeasure ν⟩
    · simp only [Kernel.ofFunOfCountable, law, step, Fin.sum_univ_two,
        Kernel.coe_mk, φ, ν, Measure.toSignedMeasure_apply_measurable hB]
      cases h : IsGoodPair v xa.1 xa.2 <;> simp [h, PMF.toMeasure_pure]
    · simp only [φ]
      split_ifs <;> simp

-- The value of a policy `π`: the probability `M⁻¹ ∑ j, π(mid j)(v j)` of reaching `good`.
private theorem twoStageValue_eq (M : ℕ) [NeZero M] (v : Fin M → Bool)
    (π : State M → PMF Bool) :
    twoStageValue (init M) (step v) (reward M) π =
      ((M : ℝ≥0∞)⁻¹ * ∑ j, π (mid j) (v j)).toReal := by
  rw [twoStageValue, PMF.expect_eq_sum, ← good_eq]
  simp [reward]

-- The probabilities of the good and of the bad actions add up to one.
private theorem good_add_bad (M : ℕ) [NeZero M] (v : Fin M → Bool)
    (π : State M → PMF Bool) :
    (M : ℝ≥0∞)⁻¹ * ∑ j, π (mid j) (v j) + (M : ℝ≥0∞)⁻¹ * ∑ j, π (mid j) (!v j) = 1 := by
  rw [← mul_add, ← Finset.sum_add_distrib]
  have h : ∀ j, π (mid j) (v j) + π (mid j) (!v j) = 1 := fun j => by
    have := PMF.tsum_coe (π (mid j))
    rw [tsum_bool] at this
    cases v j <;> simpa [add_comm] using this
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by simp [NeZero.ne M]) (ENNReal.natCast_ne_top M)

-- The policy that plays the good action `v j` at every state `mid j`.
private noncomputable def optimal (v : Fin M → Bool) : State M → PMF Bool
  | mid j => PMF.pure (v j)
  | _ => PMF.pure false

-- Flipping the good action of the state `mid j`.
private def flipAt (j : Fin M) : (Fin M → Bool) ≃ (Fin M → Bool) where
  toFun v := Function.update v j (!v j)
  invFun v := Function.update v j (!v j)
  left_inv v := by simp
  right_inv v := by simp

private theorem flipAt_apply_self (j : Fin M) (v : Fin M → Bool) : flipAt j v j = !v j := by
  simp [flipAt]

-- Flipping the good action of `mid j` changes the transitions only at `mid j`.
private theorem step_flipAt (j : Fin M) (v : Fin M → Bool) (x : State M)
    (hx : x ∉ ({mid j} : Set (State M))) :
    step (flipAt j v) x = step v x := by
  funext a
  cases x with
  | mid j' =>
    have hj : j' ≠ j := fun h => hx (by simp [h])
    simp [step, IsGoodPair, flipAt, Function.update_of_ne hj]
  | _ => rfl

-- The probability that the stage-`1` state differs from `mid j` is `1 - 1/M`; its `n`-th power is
-- at least `1/2` when `2 n ≤ M`.
private theorem one_half_le_init_compl (M : ℕ) [NeZero M] (n : ℕ) (hn : 2 * n ≤ M) (j : Fin M) :
    (1 / 2 : ℝ≥0∞) ≤
      (init M).toOuterMeasure ({mid j} : Set (State M))ᶜ ^ n := by
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  have hM : (0 : ℝ) < M := by exact_mod_cast hM1
  have hpre : mid ⁻¹' ({mid j} : Set (State M))ᶜ = ({j} : Set (Fin M))ᶜ := by
    ext i
    simp [mid_injective.eq_iff]
  rw [init, PMF.toOuterMeasure_map_apply, hpre, PMF.toOuterMeasure_uniformFintype_apply,
    Fintype.card_compl_set, Fintype.card_fin, Set.card_singleton]
  have hr : (0 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) / M := by positivity
  rw [← ENNReal.ofReal_natCast (M - 1), ← ENNReal.ofReal_natCast M,
    ← ENNReal.ofReal_div_of_pos hM, ← ENNReal.ofReal_pow hr]
  have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [h12]
  refine ENNReal.ofReal_le_ofReal ?_
  have heq : ((M - 1 : ℕ) : ℝ) / M = 1 + -(1 / (M : ℝ)) := by
    rw [Nat.cast_sub hM1]
    field_simp
    ring
  rw [heq]
  have ha : -2 ≤ -(1 / (M : ℝ)) := by
    have : 1 / (M : ℝ) ≤ 1 := by
      rw [div_le_one hM]
      exact_mod_cast hM1
    linarith
  have hnM : (n : ℝ) / M ≤ 1 / 2 := by
    rw [div_le_iff₀ hM]
    have : (2 * n : ℝ) ≤ M := by exact_mod_cast hn
    linarith
  have hx : (n : ℝ) * -(1 / (M : ℝ)) = -(n / M) := by ring
  calc (1 / 2 : ℝ) ≤ 1 + n * -(1 / (M : ℝ)) := by linarith
    _ ≤ (1 + -(1 / (M : ℝ))) ^ n := one_add_mul_le_pow ha n

end LowRankLowerBound

/-! ### The lower bound -/

open LowRankLowerBound LowRankLowerBound.State in
/-- **Lower bound for learning low-rank MDPs without realizable embedding classes.** Let $M \ge 1$
and $n$ be natural numbers with $2 n \le M$, and consider the two-stage episodic Markov decision
processes on the $M + 3$ states of `LowRankLowerBound.State M` (a starting state `start`, $M$
states `mid j`, and two states `good` and `bad`) with the two actions of `Bool`, given by
probability mass functions $P_0(\cdot \mid x, a)$ and $P_1(\cdot \mid x, a)$ for
their two stages: the process starts in `start` with the single action `false` at time $0$, draws
$x_1 \sim P_0(\cdot \mid \mathrm{start}, \mathrm{false})$ and, after the action $a_1$,
$x_2 \sim P_1(\cdot \mid x_1, a_1)$. The reward is $R(x_2)$, $1$ at `good` and $0$ elsewhere
(`LowRankLowerBound.reward`), and the value of a policy $\pi$, a probability mass function
$\pi(\cdot \mid x)$ on the actions for each state $x$, is the expected reward when
$a_1 \sim \pi(\cdot \mid x_1)$ (`twoStageValue`). An algorithm collects $n$ episodes: in episode
$k + 1$ it draws $a_1$ from a law $\mathrm{act}(k, o, x_1)$, given the observations
$o = ((x_1, a_1, x_2)_i)_{i < k}$ of the first $k$ episodes and the current state $x_1$, and then it
outputs a policy $\hat\pi$ drawn from a probability mass function $\mathrm{out}(o)$ on the policies,
given the observations $o$ of the $n$ episodes, whose law is `twoStageHistoryLaw`. This covers
every algorithm whose output takes countably many values given its observations, in particular
every algorithm that outputs a deterministic policy. For every such algorithm there are $P_0$ and
$P_1$ such that:

1. the state of stage $1$ is one of the states `mid j` and that of stage $2$ is `good` or `bad`:
   $P_0(\cdot \mid \mathrm{start}, \mathrm{false})$ is supported on the states `mid j`, and every
   $P_1(\cdot \mid x, a)$ on $\{\mathrm{good}, \mathrm{bad}\}$;
2. the kernels $T_h(\cdot \mid x, a) = P_h(\cdot \mid x, a)$ form a low-rank MDP of dimension $2$
   (`IsLowRankMDP`);
3. every policy has value at most $1$, and some policy has value $1$;
4. with probability at least $1/8$, over the observations and the output, the policy $\hat\pi$ is at
   least $1/8$-suboptimal: its value is at most $1 - 1/8$.

Proof idea: stage $0$ moves to a state `mid j` uniformly at random, and for a vector $v$ of good
actions the action $v_j$ at `mid j` leads to `good` and the other one to `bad`. The observations do
not depend on $v_j$ unless they visit `mid j`, which the $n$ episodes miss with probability
$(1 - 1/M)^n \ge 1/2$. Pairing $v$ with $v$ flipped at $j$ shows that the expected suboptimality of
$\hat\pi$, averaged over $v$, is at least $1/4$; for a $v$ where it is at least $1/4$, a
suboptimality with values in $[0, 1]$ is at least $1/8$ with probability at least $1/8$.

Source: A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and
Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Proposition 5 in Appendix A.2 and
its proof, a low-rank MDP over $M$ states (those of stage $1$) with rank $2$ and horizon $2$;
Section 2 cites it for the claim that the low-rank assumption alone, without Assumption 1, does not
give performance guarantees independent of the size of the state space. -/
theorem exists_lowRankMDP_suboptimal (M n : ℕ) [NeZero M] (hn : 2 * n ≤ M)
    (act : (k : ℕ) → (Fin k → LowRankLowerBound.State M × Bool × LowRankLowerBound.State M) →
      LowRankLowerBound.State M → PMF Bool)
    (out : (Fin n → LowRankLowerBound.State M × Bool × LowRankLowerBound.State M) →
      PMF (LowRankLowerBound.State M → PMF Bool)) :
    ∃ P : Fin 2 → LowRankLowerBound.State M × Bool → PMF (LowRankLowerBound.State M),
      (P 0 (start, false)).support ⊆ Set.range mid ∧ (∀ xa, (P 1 xa).support ⊆ {good, bad}) ∧
      IsLowRankMDP (fun h => Kernel.ofFunOfCountable fun xa => (P h xa).toMeasure) 2 ∧
      (∀ π, twoStageValue (P 0 (start, false)) (fun x a => P 1 (x, a))
        (LowRankLowerBound.reward M) π ≤ 1) ∧
      (∃ π, twoStageValue (P 0 (start, false)) (fun x a => P 1 (x, a))
        (LowRankLowerBound.reward M) π = 1) ∧
      (1 / 8 : ℝ≥0∞) ≤ ((twoStageHistoryLaw (P 0 (start, false)) (fun x a => P 1 (x, a)) act
        n).bind out).toOuterMeasure {π | twoStageValue (P 0 (start, false))
          (fun x a => P 1 (x, a)) (LowRankLowerBound.reward M) π ≤ 1 - 1 / 8} := by
  -- The law of the data, the loss of a policy and its expectation under the data's law.
  set p : (Fin M → Bool) → PMF (Fin n → State M × Bool × State M) :=
    fun v => twoStageHistoryLaw (init M) (step v) act n with hp
  set L : (Fin M → Bool) → (State M → PMF Bool) → ℝ≥0∞ :=
    fun v π => (M : ℝ≥0∞)⁻¹ * ∑ j, π (mid j) (!v j) with hL
  set c : Fin M → (Fin n → State M × Bool × State M) → Bool → ℝ≥0∞ :=
    fun j hist b => ∑' π, out hist π * π (mid j) b with hc
  set E : (Fin M → Bool) → ℝ≥0∞ :=
    fun v => ∑' hist, p v hist * ∑' π, out hist π * L v π with hE
  set U : Fin M → (Fin n → State M × Bool × State M) → ℝ≥0∞ :=
    fun j hist => if ∀ i, (hist i).1 ∉ ({mid j} : Set (State M)) then 1 else 0 with hU
  have hMne : (M : ℝ≥0∞) ≠ 0 := by simp [NeZero.ne M]
  have hMtop : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
  -- The expected loss is an average over the states `mid j`.
  have hE' : ∀ v, E v = (M : ℝ≥0∞)⁻¹ * ∑ j, ∑' hist, p v hist * c j hist (!v j) := fun v => by
    have hin : ∀ hist, ∑' π, out hist π * L v π = (M : ℝ≥0∞)⁻¹ * ∑ j, c j hist (!v j) :=
      fun hist => by
        simp only [hL, hc]
        rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun π => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    simp only [hE, hin]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun hist => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  -- Laws that differ by flipping the good action of `mid j` agree on the data avoiding `mid j`.
  have hsym : ∀ j v (F : (Fin n → State M × Bool × State M) → ℝ≥0∞),
      ∑' hist, p (flipAt j v) hist * (U j hist * F hist) =
        ∑' hist, p v hist * (U j hist * F hist) := fun j v F =>
    tsum_twoStageHistoryLaw_congr (init M) act (step_flipAt j v) n _
      fun hist ⟨i, hi⟩ => by
        have : ¬ ∀ i, (hist i).1 ∉ ({mid j} : Set (State M)) := fun h => h i hi
        simp only [hU, ite_eq_right_iff.2 (fun h => absurd h this), zero_mul]
  have hcsum : ∀ j hist, c j hist true + c j hist false = 1 := fun j hist => by
    simp only [hc]
    rw [← tsum_add]
    have : ∀ π : State M → PMF Bool, π (mid j) true + π (mid j) false = 1 := fun π => by
      have := PMF.tsum_coe (π (mid j))
      rwa [tsum_bool, add_comm] at this
    simp_rw [← mul_add, this, mul_one]
    exact PMF.tsum_coe _
  -- Pairing each `v` with its flip at `j`: the data avoiding `mid j` cannot tell them apart.
  have hA : ∀ j, 2 * ∑ v, ∑' hist, p v hist * (U j hist * c j hist (!v j)) =
      ∑ v : Fin M → Bool, (init M).toOuterMeasure ({mid j} : Set (State M))ᶜ ^
        n := fun j => by
    rw [two_mul]
    conv_lhs => arg 1; rw [← (flipAt j).sum_comp]
    simp_rw [flipAt_apply_self, Bool.not_not, hsym]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← tsum_add, ← tsum_twoStageHistoryLaw_avoid (init M) (step v)
      act {mid j} n]
    refine tsum_congr fun hist => ?_
    rw [← mul_add, ← mul_add]
    have : c j hist (v j) + c j hist (!v j) = 1 := by
      cases v j
      · rw [add_comm]; exact hcsum j hist
      · exact hcsum j hist
    rw [this, mul_one]
  -- The average expected loss is at least `1/4`.
  have hB : ∑ _v : Fin M → Bool, (1 / 4 : ℝ≥0∞) ≤ ∑ v, E v := by
    have h1 : ∑ v, E v ≥
        (M : ℝ≥0∞)⁻¹ * ∑ j, ∑ v, ∑' hist, p v hist * (U j hist * c j hist (!v j)) := by
      simp_rw [hE']
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine mul_le_mul_right (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun v _ =>
        tsum_le_tsum fun hist => mul_le_mul_right ?_ _) _
      have hU1 : U j hist ≤ 1 := by
        simp only [hU]
        split_ifs <;> simp
      calc U j hist * c j hist (!v j) ≤ 1 * c j hist (!v j) := mul_le_mul_left hU1 _
        _ = c j hist (!v j) := one_mul _
    have h2 : 2 * ((M : ℝ≥0∞)⁻¹ * ∑ j, ∑ v, ∑' hist, p v hist * (U j hist * c j hist (!v j))) ≥
        2 * ∑ _v : Fin M → Bool, (1 / 4 : ℝ≥0∞) := by
      rw [mul_left_comm, Finset.mul_sum]
      simp_rw [hA]
      calc (M : ℝ≥0∞)⁻¹ * ∑ j : Fin M, ∑ v : Fin M → Bool,
            (init M).toOuterMeasure ({mid j} : Set (State M))ᶜ ^ n
          ≥ (M : ℝ≥0∞)⁻¹ * ∑ _j : Fin M, ∑ _v : Fin M → Bool, (1 / 2 : ℝ≥0∞) :=
            mul_le_mul_right (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun v _ =>
              one_half_le_init_compl M n hn j) _
        _ = 2 * ∑ _v : Fin M → Bool, (1 / 4 : ℝ≥0∞) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            ENNReal.inv_mul_cancel hMne hMtop, one_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [← ENNReal.toReal_eq_toReal_iff' (by simp)
            (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (by simp))]
          simp [ENNReal.toReal_mul]
          norm_num
    have := h2.trans (mul_le_mul_right h1 2)
    exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 this
  -- The expected loss is at most the probability of a loss of at least `1/8`, plus `1/8`.
  have hLle : ∀ v π, L v π ≤ 1 := fun v π => by
    have := good_add_bad M v π
    calc L v π ≤ (M : ℝ≥0∞)⁻¹ * ∑ j, π (mid j) (v j) + L v π := le_add_self
      _ = 1 := this
  have hEbad : ∀ v, E v ≤ ((p v).bind out).toOuterMeasure {π | 1 / 8 ≤ L v π} + 1 / 8 :=
    fun v => by
      rw [PMF.toOuterMeasure_bind_apply]
      have hpt : ∀ hist π, out hist π * L v π ≤
          {π | 1 / 8 ≤ L v π}.indicator (out hist) π + out hist π * (1 / 8) := fun hist π => by
        by_cases hπ : π ∈ {π | 1 / 8 ≤ L v π}
        · rw [Set.indicator_of_mem hπ]
          calc out hist π * L v π ≤ out hist π * 1 := mul_le_mul_right (hLle v π) _
            _ ≤ out hist π + out hist π * (1 / 8) := by rw [mul_one]; exact le_self_add
        · rw [Set.indicator_of_notMem hπ, zero_add]
          exact mul_le_mul_right (le_of_lt (not_le.1 hπ)) _
      have hin : ∀ hist, ∑' π, out hist π * L v π ≤
          (out hist).toOuterMeasure {π | 1 / 8 ≤ L v π} + 1 / 8 := fun hist => by
        rw [PMF.toOuterMeasure_apply]
        refine (tsum_le_tsum (hpt hist)).trans_eq ?_
        rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      calc E v ≤ ∑' hist, p v hist * ((out hist).toOuterMeasure {π | 1 / 8 ≤ L v π} + 1 / 8) :=
            tsum_le_tsum fun hist => mul_le_mul_right (hin hist) _
        _ = _ := by
          simp_rw [mul_add]
          rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  -- Some `v` makes the algorithm fail with probability at least `1/8`.
  obtain ⟨v, hv⟩ : ∃ v, (1 / 8 : ℝ≥0∞) ≤ ((p v).bind out).toOuterMeasure {π | 1 / 8 ≤ L v π} := by
    by_contra hcon
    push Not at hcon
    have h8 : (1 / 8 : ℝ≥0∞) + 1 / 8 = 1 / 4 := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp)
        (by simp)]
      simp
      norm_num
    have hlt : ∑ v, E v < ∑ _v : Fin M → Bool, (1 / 4 : ℝ≥0∞) :=
      ENNReal.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ =>
        (hEbad v).trans_lt (h8 ▸ ENNReal.add_lt_add_right (by simp) (hcon v))
    exact absurd hB (not_le.2 hlt)
  refine ⟨law M v, fun x hx => ?_, fun xa x hx => ?_, isLowRankMDP_law M v, fun π => ?_, ?_, ?_⟩
  · change x ∈ ((PMF.uniformFintype (Fin M)).map mid).support at hx
    rw [PMF.support_map] at hx
    obtain ⟨j, -, rfl⟩ := hx
    exact ⟨j, rfl⟩
  · change x ∈ (step v xa.1 xa.2).support at hx
    simp only [step, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    split_ifs <;> simp
  · change twoStageValue (init M) (step v) (reward M) π ≤ 1
    rw [twoStageValue_eq]
    have hG : (M : ℝ≥0∞)⁻¹ * ∑ j, π (mid j) (v j) ≤ 1 :=
      (good_add_bad M v π) ▸ le_self_add
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
  · refine ⟨optimal v, ?_⟩
    change twoStageValue (init M) (step v) (reward M) _ = 1
    rw [twoStageValue_eq]
    simp only [optimal, PMF.pure_apply, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [ENNReal.inv_mul_cancel hMne hMtop, ENNReal.toReal_one]
  · change (1 / 8 : ℝ≥0∞) ≤ ((p v).bind out).toOuterMeasure {π | twoStageValue (init M)
      (step v) (reward M) π ≤ 1 - 1 / 8}
    refine hv.trans (measure_mono fun π hπ => ?_)
    simp only [Set.mem_ofPred_eq] at hπ ⊢
    rw [twoStageValue_eq]
    have hsum := good_add_bad M v π
    have hG : (M : ℝ≥0∞)⁻¹ * ∑ j, π (mid j) (v j) ≤ 1 - 1 / 8 := by
      refine ENNReal.le_sub_of_add_le_right (by simp) ?_
      calc (M : ℝ≥0∞)⁻¹ * ∑ j, π (mid j) (v j) + 1 / 8 ≤
            (M : ℝ≥0∞)⁻¹ * ∑ j, π (mid j) (v j) + L v π := add_le_add le_rfl hπ
        _ = 1 := hsum
    calc ((M : ℝ≥0∞)⁻¹ * ∑ j, π (mid j) (v j)).toReal ≤ (1 - 1 / 8 : ℝ≥0∞).toReal :=
          ENNReal.toReal_mono (by simp) hG
      _ = 1 - 1 / 8 := by
        rw [ENNReal.toReal_sub_of_le (by norm_num) ENNReal.one_ne_top]
        simp

end Cslib.Algorithms.Lean.MarkovDecision
