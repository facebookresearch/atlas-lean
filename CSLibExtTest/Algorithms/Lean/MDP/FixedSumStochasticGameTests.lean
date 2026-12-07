/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.FixedSumStochasticGame
import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyStationary
import MathlibExt.Probability.ProbabilityMassFunction.SeparationDistance
import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

/-! # Tests for fixed-sum stochastic games -/

namespace Cslib.Algorithms.Lean.MarkovDecision

open FixedSumStochasticGame Filter Topology

private noncomputable def heads (X : Type) (x : X) : Policy Unit Bool Bool X :=
  fun _ _ => PMF.pure x

-- In a game with one state, an agent that draws its action from `p` after every history earns `c`
-- in expectation at every step, against every adversary, when `p` earns `c` against every action
-- of the adversary; so its `T`-step value is `c` for every horizon `T`.
private theorem oneState_averageValue (G : FixedSumStochasticGame Unit Bool Bool) (p : PMF Bool)
    (c : ℝ) (hc : ∀ s b, ∑ a, (p a).toReal * G.reward s (a, b) = c) (s : Unit)
    (ρ : Policy Unit Bool Bool Bool) (T : ℕ+) : G.averageValue s (fun _ _ => p) ρ T = c := by
  obtain ⟨⟩ := s
  have hstep (t : ℕ) :
      HistoryPolicy.expectedReward G.toMDP G.stochastic (G.jointPolicy (fun _ _ => p) ρ) () t =
        c := by
    unfold HistoryPolicy.expectedReward
    change ∑ q : MarkovDecision.History Unit (Bool × Bool) t × ((Bool × Bool) × Unit),
        (HistoryPolicy.law G.toMDP G.stochastic (G.jointPolicy (fun _ _ => p) ρ) () (t + 1)
          q).toReal * G.reward (History.last t q.1) q.2.1 = c
    refine (HistoryPolicy.sum_law_succ_mul G.toMDP G.stochastic _ () t
      (fun x ab _ => G.reward (History.last t x) ab)).trans ?_
    have hinner (x : MarkovDecision.History Unit (Bool × Bool) t) :
        ∑ ab, ((G.jointPolicy (fun _ _ => p) ρ).actionLaw t x ab).toReal *
          ∑ s, G.prob (History.last t x) ab s * G.reward (History.last t x) ab = c := by
      simp only [← Finset.sum_mul, G.stochastic.2, one_mul]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [jointPolicy, InformationTheory.prodJoint_apply, ENNReal.toReal_mul]
      have hb (b : Bool) : ∑ a, (p a).toReal * (ρ t (G.withPayoffs t x) b).toReal *
          G.reward (History.last t x) (a, b) = (ρ t (G.withPayoffs t x) b).toReal * c := by
        rw [← hc (History.last t x) b, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      simp only [hb, ← Finset.sum_mul, MetaMathlibExt.pmfReal_sum, one_mul]
    simp only [hinner]
    rw [← Finset.sum_mul, MetaMathlibExt.pmfReal_sum, one_mul]
  have hT : ((T : ℕ) : ℝ) ≠ 0 := by exact_mod_cast T.ne_zero
  rw [averageValue_eq_sum_expectedReward]
  simp only [hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-! ### Matching pennies as a one-state game -/

-- The agent wins `1` when the two coins match, the adversary when they differ.
private noncomputable def pennies : FixedSumStochasticGame Unit Bool Bool where
  reward _ ab := if ab.1 = ab.2 then 1 else 0
  prob _ _ _ := 1
  adversaryReward _ ab := if ab.1 = ab.2 then 0 else 1
  stochastic := ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp⟩
  fixedSum _ := ⟨1, fun ab => by split_ifs <;> norm_num⟩
  rmax := 1
  reward_mem _ ab := by split_ifs <;> norm_num
  adversaryReward_mem _ ab := by split_ifs <;> norm_num

-- A history records the payoffs of each joint action.
example : pennies.withPayoffs 1 ((), (true, false), ()) = ((), ((true, false), (0, 1)), ()) := by
  simp [withPayoffs, pennies, History.last]

-- The stage game in strategic form: heads (`true`) against tails pays the agent `0` and the
-- adversary `1`.
example :
    (pennies.stageGame ()).payoff false (fun p => match p with | false => true | true => false) =
      0 := by
  simp [stageGame, pennies]

example :
    (pennies.stageGame ()).payoff true (fun p => match p with | false => true | true => false) =
      1 := by
  simp [stageGame, pennies]

-- Its two payoffs have a constant sum.
example (σ : ∀ p, stageActions Bool Bool p) :
    (pennies.stageGame ()).payoff false σ + (pennies.stageGame ()).payoff true σ = 1 := by
  simp only [stageGame, pennies, cond]
  split_ifs <;> norm_num

-- After any history, heads for the agent against tails for the adversary is drawn with
-- probability `1`, and heads against heads with probability `0`.
example (t : ℕ) (h : MarkovDecision.History Unit (Bool × Bool) t) :
    (pennies.jointPolicy (heads Bool true) (heads Bool false)).actionLaw t h (true, false) = 1 := by
  simp [jointPolicy, heads, InformationTheory.prodJoint_apply]

example (t : ℕ) (h : MarkovDecision.History Unit (Bool × Bool) t) :
    (pennies.jointPolicy (heads Bool true) (heads Bool false)).actionLaw t h (true, true) = 0 := by
  simp [jointPolicy, heads, InformationTheory.prodJoint_apply]

private theorem pennies_law_one (π : Policy Unit Bool Bool Bool) (ρ : Policy Unit Bool Bool Bool)
    (a b : Bool) :
    (HistoryPolicy.law pennies.toMDP pennies.stochastic (pennies.jointPolicy π ρ) () 1
      ((), (a, b), ())).toReal = (π 0 () a).toReal * (ρ 0 () b).toReal := by
  rw [HistoryPolicy.law_toReal_apply_succ _ _ _ () 0 () (a, b) (), HistoryPolicy.law_toReal_apply,
    show (pennies.jointPolicy π ρ).actionLaw 0 () =
      InformationTheory.prodJoint (π 0 ()) (ρ 0 ()) from rfl, InformationTheory.prodJoint_apply]
  simp [HistoryPolicy.weight, HistoryPolicy.factors, History.origin, pennies, ENNReal.toReal_mul]

-- The one-step value is the expected payoff of the first joint action.
private theorem pennies_averageValue_one (π : Policy Unit Bool Bool Bool)
    (ρ : Policy Unit Bool Bool Bool) :
    pennies.averageValue () π ρ 1 =
      ∑ a : Bool, ∑ b : Bool, (π 0 () a).toReal * (ρ 0 () b).toReal * (if a = b then 1 else 0) := by
  rw [averageValue_eq_sum_expectedReward]
  simp only [PNat.one_coe, Finset.range_one, Finset.sum_singleton, Nat.cast_one, div_one]
  unfold HistoryPolicy.expectedReward
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_unique]
  exact congrArg₂ (· * ·) (pennies_law_one π ρ a b) rfl

-- When both coins show heads the agent wins; against tails it loses.
example : pennies.averageValue () (heads Bool true) (heads Bool true) 1 = 1 := by
  rw [pennies_averageValue_one]
  simp [heads]

example : pennies.averageValue () (heads Bool true) (heads Bool false) 1 = 0 := by
  rw [pennies_averageValue_one]
  simp [heads]

-- A fair coin earns `1 / 2` against every adversary at every horizon, so it guarantees `1 / 2`.
private theorem pennies_fair (ρ : Policy Unit Bool Bool Bool) (T : ℕ+) :
    pennies.averageValue () (fun _ _ => PMF.uniformFintype Bool) ρ T = 1 / 2 :=
  oneState_averageValue pennies _ _ (fun _ b => by
    cases b <;> norm_num [Fintype.sum_bool, PMF.uniformFintype_apply, pennies]) () ρ T

example (T : ℕ+) :
    pennies.guaranteedValue () (fun _ _ => PMF.uniformFintype Bool) T = 1 / 2 := by
  have : Nonempty (Policy Unit Bool Bool Bool) := ⟨heads Bool true⟩
  simp only [guaranteedValue, pennies_fair, ciInf_const]

-- Heads against tails at every step: the agent's payoff is `0` at every step, for every horizon.
private theorem pennies_heads_tails (T : ℕ+) :
    pennies.averageValue () (heads Bool true) (heads Bool false) T = 0 := by
  rw [averageValue_eq_sum_expectedReward]
  refine div_eq_zero_iff.2 (Or.inl (Finset.sum_eq_zero fun t _ => ?_))
  unfold HistoryPolicy.expectedReward
  refine Finset.sum_eq_zero fun p _ => ?_
  obtain ⟨x, ⟨a, b⟩, s'⟩ := p
  rw [HistoryPolicy.law_toReal_apply_succ]
  cases a <;> cases b <;>
    simp [jointPolicy, heads, InformationTheory.prodJoint_apply, pennies]

-- So the guaranteed value of always playing heads is `0` at every horizon, and so is its
-- long-run value: the infimum over adversaries finds the losing response.
private theorem pennies_guaranteedValue_heads (T : ℕ+) :
    pennies.guaranteedValue () (heads Bool true) T = 0 :=
  le_antisymm ((pennies.guaranteedValue_le_averageValue _ _ _ _).trans
    (pennies_heads_tails T).le) (pennies.guaranteedValue_nonneg _ _ _)

example : pennies.longRunValue () (heads Bool true) = 0 := by
  simp only [longRunValue, pennies_guaranteedValue_heads, liminf_const]

example : ∃ ρ : Policy Unit Bool Bool Bool, (∀ t h, ∃ b, ρ t h = PMF.pure b) ∧
    pennies.guaranteedValue () (heads Bool true) 1 =
      pennies.averageValue () (heads Bool true) ρ 1 :=
  let ⟨ρ, hdet, heq, _⟩ := pennies.exists_deterministic_minimizer () (heads Bool true) 1
  ⟨ρ, hdet, heq⟩

/-! ### A game with a constant payoff -/

-- The agent always receives `1 / 2`, so every policy has value `1 / 2`.
private noncomputable def flat : FixedSumStochasticGame Unit Bool Bool where
  reward _ _ := 1 / 2
  prob _ _ _ := 1
  adversaryReward _ _ := 1 / 2
  stochastic := ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp⟩
  fixedSum _ := ⟨1, fun _ => by norm_num⟩
  rmax := 1
  reward_mem _ _ := by norm_num
  adversaryReward_mem _ _ := by norm_num

private theorem flat_discountedReturn : ∀ (t : ℕ) (h : MarkovDecision.History Unit (Bool × Bool) t),
    History.discountedReturn flat.toMDP 1 t h = t / 2
  | 0, _ => by simp [History.discountedReturn]
  | t + 1, h => by
    rw [History.discountedReturn, flat_discountedReturn t h.1]
    simp only [flat, one_pow, one_mul]
    push_cast
    ring

private theorem flat_averageValue (s : Unit) (π : Policy Unit Bool Bool Bool)
    (ρ : Policy Unit Bool Bool Bool) (T : ℕ+) : flat.averageValue s π ρ T = 1 / 2 := by
  have hT : ((T : ℕ) : ℝ) ≠ 0 := by exact_mod_cast T.ne_zero
  rw [averageValue, HistoryPolicy.truncatedDiscountedValue]
  simp only [flat_discountedReturn]
  rw [← Finset.sum_mul, MetaMathlibExt.pmfReal_sum, one_mul]
  field_simp

private theorem flat_guaranteedValue (s : Unit) (π : Policy Unit Bool Bool Bool) (T : ℕ+) :
    flat.guaranteedValue s π T = 1 / 2 := by
  have : Nonempty (Policy Unit Bool Bool Bool) := ⟨heads Bool true⟩
  simp only [guaranteedValue, flat_averageValue, ciInf_const]

example (π : Policy Unit Bool Bool Bool) : flat.longRunValue () π = 1 / 2 := by
  simp only [longRunValue, flat_guaranteedValue, liminf_const]

private theorem flat_value (π : Policy Unit Bool Bool Bool) : flat.value π = 1 / 2 := by
  simp only [value, longRunValue, flat_guaranteedValue, liminf_const, ciInf_const]

-- With `ε = 0` no policy mixes, as `Π(ε, T)` asks for a strict inequality, and with `ε > 0`
-- every policy mixes at once.
private theorem flat_mixingPolicies_zero (T : ℕ+) : flat.mixingPolicies 0 T = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun π hπ => by
    have := hπ () (heads Bool true) T le_rfl
    rw [flat_value, flat_averageValue] at this
    linarith

private theorem flat_mixingPolicies_pos {ε : ℝ} (hε : 0 < ε) (T : ℕ+) :
    flat.mixingPolicies ε T = Set.univ :=
  Set.eq_univ_of_forall fun π s ρ t _ => by
    rw [flat_value, flat_averageValue]
    linarith

example (π : Policy Unit Bool Bool Bool) {ε : ℝ} (hε : 0 < ε) :
    flat.returnMixingTime hε π = 1 :=
  le_antisymm (flat.returnMixingTime_le hε (by rw [flat_mixingPolicies_pos hε]; trivial)) one_le

-- `Opt` is the guaranteed value `1 / 2` when policies mix, and `0` over the empty set `Π(0, T)`.
example {ε : ℝ} (hε : 0 < ε) (T : ℕ+) : flat.optValue ε T () = 1 / 2 := by
  have : Nonempty (flat.mixingPolicies ε T) :=
    ⟨⟨heads Bool true, by rw [flat_mixingPolicies_pos hε]; trivial⟩⟩
  simp only [optValue, flat_guaranteedValue, ciSup_const]

example (T : ℕ+) : flat.optValue 0 T () = 0 := by
  have : IsEmpty (flat.mixingPolicies 0 T) := Set.isEmpty_coe_sort.2 (flat_mixingPolicies_zero T)
  exact Real.iSup_of_isEmpty _

/-! ### A game in which the agent picks its payoff -/

-- The agent's action `true` pays it `1` and `false` pays `0`, whatever the adversary does.
private noncomputable def bet : FixedSumStochasticGame Unit Bool Bool where
  reward _ ab := if ab.1 then 1 else 0
  prob _ _ _ := 1
  adversaryReward _ ab := if ab.1 then 0 else 1
  stochastic := ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp⟩
  fixedSum _ := ⟨1, fun ab => by split_ifs <;> norm_num⟩
  rmax := 1
  reward_mem _ ab := by split_ifs <;> norm_num
  adversaryReward_mem _ ab := by split_ifs <;> norm_num

-- Always playing `x` earns `1` or `0` at every step, against every adversary.
private theorem bet_averageValue (x : Bool) (s : Unit) (ρ : Policy Unit Bool Bool Bool) (T : ℕ+) :
    bet.averageValue s (heads Bool x) ρ T = if x then 1 else 0 :=
  oneState_averageValue bet (PMF.pure x) _ (fun _ _ => by
    cases x <;> simp [PMF.pure_apply, bet]) s ρ T

private theorem bet_guaranteedValue (x : Bool) (s : Unit) (T : ℕ+) :
    bet.guaranteedValue s (heads Bool x) T = if x then 1 else 0 := by
  have : Nonempty (Policy Unit Bool Bool Bool) := ⟨heads Bool true⟩
  simp only [guaranteedValue, bet_averageValue, ciInf_const]

private theorem bet_value (x : Bool) : bet.value (heads Bool x) = if x then 1 else 0 := by
  simp only [value, longRunValue, bet_guaranteedValue, liminf_const, ciInf_const]

-- For `ε > 0` both constant policies mix at once, with guaranteed values `1` and `0`.
private theorem bet_mem_mixingPolicies (x : Bool) {ε : ℝ} (hε : 0 < ε) (T : ℕ+) :
    heads Bool x ∈ bet.mixingPolicies ε T := fun s ρ t _ => by
  rw [bet_value, bet_averageValue]
  linarith

-- So `Opt(Π(ε, T))`, a supremum, is `1`, the larger of the two; an infimum would give `0`.
example {ε : ℝ} (hε : 0 < ε) (T : ℕ+) : bet.optValue ε T () = 1 := by
  refine le_antisymm (bet.optValue_le_rmax ε T ()) ?_
  have h := bet.guaranteedValue_le_optValue (bet_mem_mixingPolicies true hε T) ()
  rw [bet_guaranteedValue] at h
  simpa using h

example {ε : ℝ} (hε : 0 < ε) (T : ℕ+) :
    heads Bool false ∈ bet.mixingPolicies ε T ∧
      bet.guaranteedValue () (heads Bool false) T = 0 :=
  ⟨bet_mem_mixingPolicies false hε T, by rw [bet_guaranteedValue]; rfl⟩

/-! ### A game with two absorbing states -/

-- Each state keeps the play forever; `true` pays the agent `1` and `false` pays `0`.
private noncomputable def split : FixedSumStochasticGame Bool Bool Bool where
  reward s _ := if s then 1 else 0
  prob s _ s' := if s' = s then 1 else 0
  adversaryReward s _ := if s then 0 else 1
  stochastic := ⟨fun s _ s' => by cases s <;> cases s' <;> simp, fun s _ => by cases s <;> simp⟩
  fixedSum _ := ⟨1, fun _ => by split_ifs <;> norm_num⟩
  rmax := 1
  reward_mem s _ := by split_ifs <;> norm_num
  adversaryReward_mem s _ := by split_ifs <;> norm_num

-- The play stays in its start state: the expected payoff of the state after `t` steps.
private theorem split_sum_law (π ρ : Policy Bool Bool Bool Bool) (s₀ : Bool) :
    ∀ t : ℕ, ∑ x : MarkovDecision.History Bool (Bool × Bool) t,
      (HistoryPolicy.law split.toMDP split.stochastic (split.jointPolicy π ρ) s₀ t x).toReal *
        (if History.last t x then 1 else 0) = if s₀ then 1 else 0
  | 0 => by
    rw [Finset.sum_eq_single (s₀ : MarkovDecision.History Bool (Bool × Bool) 0)]
    · rw [HistoryPolicy.law_toReal_apply, HistoryPolicy.weight, HistoryPolicy.factors,
        History.origin, List.prod_nil, mul_one, ite_eq_left rfl, one_mul]
      rfl
    · intro x _ hx
      rw [HistoryPolicy.law_toReal_apply, HistoryPolicy.weight, HistoryPolicy.factors,
        History.origin, List.prod_nil, mul_one, ite_eq_right hx, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  | t + 1 => by
    rw [← split_sum_law π ρ s₀ t]
    change ∑ q : MarkovDecision.History Bool (Bool × Bool) t × ((Bool × Bool) × Bool),
        (HistoryPolicy.law split.toMDP split.stochastic (split.jointPolicy π ρ) s₀ (t + 1)
          q).toReal * (if q.2.2 then 1 else 0) = _
    refine (HistoryPolicy.sum_law_succ_mul split.toMDP split.stochastic _ s₀ t
      (fun _ _ s => if s then 1 else 0)).trans (Finset.sum_congr rfl fun x _ => ?_)
    have hinner (ab : Bool × Bool) : ∑ s : Bool, split.prob (History.last t x) ab s *
        (if s then 1 else 0) = if History.last t x then 1 else 0 := by
      cases History.last t x <;> simp [split]
    simp only [hinner, ← Finset.sum_mul, MetaMathlibExt.pmfReal_sum, one_mul]

private theorem split_averageValue (π ρ : Policy Bool Bool Bool Bool) (s₀ : Bool) (T : ℕ+) :
    split.averageValue s₀ π ρ T = if s₀ then 1 else 0 := by
  have hstep (t : ℕ) :
      HistoryPolicy.expectedReward split.toMDP split.stochastic (split.jointPolicy π ρ) s₀ t =
        if s₀ then 1 else 0 := by
    rw [← split_sum_law π ρ s₀ t]
    unfold HistoryPolicy.expectedReward
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← HistoryPolicy.sum_law_succ_toReal split.toMDP split.stochastic _ s₀ t x, Finset.sum_mul]
    rfl
  have hT : ((T : ℕ) : ℝ) ≠ 0 := by exact_mod_cast T.ne_zero
  rw [averageValue_eq_sum_expectedReward]
  simp only [hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

private theorem split_longRunValue (π : Policy Bool Bool Bool Bool) (s₀ : Bool) :
    split.longRunValue s₀ π = if s₀ then 1 else 0 := by
  have : Nonempty (Policy Bool Bool Bool Bool) := ⟨fun _ _ => PMF.pure true⟩
  simp only [longRunValue, guaranteedValue, split_averageValue, ciInf_const, liminf_const]

-- The value, an infimum over the start states, is `0`; a supremum would give `1`.
example (π : Policy Bool Bool Bool Bool) : split.longRunValue true π = 1 := by
  rw [split_longRunValue]
  rfl

example (π : Policy Bool Bool Bool Bool) : split.value π = 0 := by
  refine le_antisymm ((split.value_le_longRunValue π false).trans ?_)
    (le_ciInf fun s => ?_)
  · rw [split_longRunValue]
    rfl
  · rw [split_longRunValue]
    cases s <;> norm_num

/-! ### A game whose averages approach their limit from below -/

-- The start state `false` pays `0` and moves to `true`, which pays `1` and stays there, whatever
-- the players do. From `false` the `t`-step average is `(t - 1) / t`, below its limit `1`.
private noncomputable def ramp : FixedSumStochasticGame Bool Bool Bool where
  reward s _ := if s then 1 else 0
  prob _ _ s' := if s' then 1 else 0
  adversaryReward s _ := if s then 0 else 1
  stochastic := ⟨fun _ _ s' => by cases s' <;> simp, fun _ _ => by simp⟩
  fixedSum _ := ⟨1, fun _ => by split_ifs <;> norm_num⟩
  rmax := 1
  reward_mem s _ := by split_ifs <;> norm_num
  adversaryReward_mem s _ := by split_ifs <;> norm_num

private theorem ramp_expectedReward (π ρ : Policy Bool Bool Bool Bool) (s₀ : Bool) (t : ℕ) :
    HistoryPolicy.expectedReward ramp.toMDP ramp.stochastic (ramp.jointPolicy π ρ) s₀ t =
      ∑ x : MarkovDecision.History Bool (Bool × Bool) t,
        (HistoryPolicy.law ramp.toMDP ramp.stochastic (ramp.jointPolicy π ρ) s₀ t x).toReal *
          (if History.last t x then 1 else 0) := by
  unfold HistoryPolicy.expectedReward
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← HistoryPolicy.sum_law_succ_toReal ramp.toMDP ramp.stochastic _ s₀ t x, Finset.sum_mul]
  rfl

private theorem ramp_expectedReward_zero (π ρ : Policy Bool Bool Bool Bool) (s₀ : Bool) :
    HistoryPolicy.expectedReward ramp.toMDP ramp.stochastic (ramp.jointPolicy π ρ) s₀ 0 =
      if s₀ then 1 else 0 := by
  rw [ramp_expectedReward, Finset.sum_eq_single (s₀ : MarkovDecision.History Bool (Bool × Bool) 0)]
  · rw [HistoryPolicy.law_toReal_apply, HistoryPolicy.weight, HistoryPolicy.factors,
      History.origin, List.prod_nil, mul_one, ite_eq_left rfl, one_mul]
    rfl
  · intro x _ hx
    rw [HistoryPolicy.law_toReal_apply, HistoryPolicy.weight, HistoryPolicy.factors,
      History.origin, List.prod_nil, mul_one, ite_eq_right hx, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

private theorem ramp_expectedReward_succ (π ρ : Policy Bool Bool Bool Bool) (s₀ : Bool) (k : ℕ) :
    HistoryPolicy.expectedReward ramp.toMDP ramp.stochastic (ramp.jointPolicy π ρ) s₀ (k + 1) =
      1 := by
  rw [ramp_expectedReward]
  change ∑ p : MarkovDecision.History Bool (Bool × Bool) k × ((Bool × Bool) × Bool),
      (HistoryPolicy.law ramp.toMDP ramp.stochastic (ramp.jointPolicy π ρ) s₀ (k + 1) p).toReal *
        (if p.2.2 then 1 else 0) = 1
  refine (HistoryPolicy.sum_law_succ_mul ramp.toMDP ramp.stochastic _ s₀ k
    (fun _ _ s => if s then 1 else 0)).trans ?_
  have hinner : ∀ (x : MarkovDecision.History Bool (Bool × Bool) k) (ab : Bool × Bool),
      ∑ s : Bool, ramp.prob (History.last k x) ab s * (if s then 1 else 0) = 1 := by
    intro x ab
    simp [ramp]
  simp only [hinner, mul_one]
  simp only [MetaMathlibExt.pmfReal_sum, mul_one]

private theorem ramp_averageValue (π ρ : Policy Bool Bool Bool Bool) (s₀ : Bool) (T : ℕ+) :
    ramp.averageValue s₀ π ρ T = ((if s₀ then 1 else 0) + ((T : ℕ) - 1 : ℝ)) / (T : ℕ) := by
  rw [averageValue_eq_sum_expectedReward]
  obtain ⟨n, hn⟩ : ∃ n, (T : ℕ) = n + 1 := ⟨(T : ℕ) - 1, by have := T.pos; omega⟩
  rw [hn, Finset.sum_range_succ', ramp_expectedReward_zero]
  simp only [ramp_expectedReward_succ, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one]
  push_cast
  ring

private theorem ramp_guaranteedValue (π : Policy Bool Bool Bool Bool) (s₀ : Bool) (T : ℕ+) :
    ramp.guaranteedValue s₀ π T = ((if s₀ then 1 else 0) + ((T : ℕ) - 1 : ℝ)) / (T : ℕ) := by
  have : Nonempty (Policy Bool Bool Bool Bool) := ⟨fun _ _ => PMF.pure true⟩
  simp only [guaranteedValue, ramp_averageValue, ciInf_const]

-- The `t`-step average from `false` is `(t - 1) / t`.
example (π ρ : Policy Bool Bool Bool Bool) (T : ℕ+) :
    ramp.averageValue false π ρ T = ((T : ℕ) - 1 : ℝ) / (T : ℕ) := by
  rw [ramp_averageValue]
  simp

-- Both long-run values are `1`, so the value of every policy is `1`.
private theorem ramp_longRunValue (π : Policy Bool Bool Bool Bool) (s₀ : Bool) :
    ramp.longRunValue s₀ π = 1 := by
  refine Tendsto.liminf_eq ?_
  cases s₀
  · have hlim : Tendsto (fun T : ℕ+ => 1 - 1 / ((T : ℕ) : ℝ)) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_atTop_nhds_zero_nat.comp tendsto_PNat_val_atTop_atTop)
      simpa using this
    refine hlim.congr fun T => ?_
    have hT : ((T : ℕ) : ℝ) ≠ 0 := by exact_mod_cast T.ne_zero
    rw [ramp_guaranteedValue]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    field_simp
  · refine tendsto_const_nhds.congr fun T => ?_
    have hT : ((T : ℕ) : ℝ) ≠ 0 := by exact_mod_cast T.ne_zero
    rw [ramp_guaranteedValue]
    simp only [↓reduceIte, add_sub_cancel, div_self hT]

private theorem ramp_value (π : Policy Bool Bool Bool Bool) : ramp.value π = 1 := by
  simp only [value, ramp_longRunValue, ciInf_const]

-- At `ε = 1 / 2` the policies that mix within `T` steps are all of them for `T = 3`, so for every
-- `T ≥ 3`, and none for `T = 2`: the average from `false` after `2` steps is `1 / 2`, not more.
private theorem ramp_mixingPolicies_three : ramp.mixingPolicies (1 / 2) 3 = Set.univ := by
  refine Set.eq_univ_of_forall fun π s ρ t ht => ?_
  have ht' : (3 : ℝ) ≤ ((t : ℕ) : ℝ) := by exact_mod_cast ht
  have hpos : (0 : ℝ) < ((t : ℕ) : ℝ) := by linarith
  rw [ramp_value, ramp_averageValue, lt_div_iff₀ hpos]
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    linarith
  · simp only [↓reduceIte]
    linarith

private theorem ramp_mixingPolicies_two : ramp.mixingPolicies (1 / 2) 2 = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun π hπ => by
    have := hπ false (fun _ _ => PMF.pure true) 2 le_rfl
    rw [ramp_value, ramp_averageValue] at this
    norm_num at this

example (π : Policy Bool Bool Bool Bool) :
    ramp.returnMixingTime (by norm_num : (0 : ℝ) < 1 / 2) π = 3 := by
  refine le_antisymm (ramp.returnMixingTime_le _ (by rw [ramp_mixingPolicies_three]; trivial)) ?_
  by_contra h
  have hle : ramp.returnMixingTime (by norm_num : (0 : ℝ) < 1 / 2) π ≤ 2 := by
    rw [not_le] at h
    exact PNat.lt_add_one_iff.1 h
  have hmem := ramp.mixingPolicies_mono hle (ramp.returnMixingTime_mem _ π)
  rw [ramp_mixingPolicies_two] at hmem
  exact hmem

-- `Opt(Π(1 / 2, 3))` from `false` is the guaranteed `3`-step value `2 / 3` of every policy, and
-- `Opt(Π(1 / 2, 2))` is `0`, the supremum over the empty set.
example : ramp.optValue (1 / 2) 3 false = 2 / 3 := by
  have : Nonempty (ramp.mixingPolicies (1 / 2) 3) :=
    ⟨⟨fun _ _ => PMF.pure true, by rw [ramp_mixingPolicies_three]; trivial⟩⟩
  simp only [optValue, ramp_guaranteedValue, ciSup_const]
  norm_num

example : ramp.optValue (1 / 2) 2 false = 0 := by
  have : IsEmpty (ramp.mixingPolicies (1 / 2) 2) := Set.isEmpty_coe_sort.2 ramp_mixingPolicies_two
  exact Real.iSup_of_isEmpty _

/-! ### Markov decision processes -/

private noncomputable def toy : MDP Unit Bool ℝ where
  reward _ a := if a then 1 else 0
  prob _ _ _ := 1

private theorem toy_stochastic : toy.Stochastic :=
  ⟨fun _ _ _ => by simp [toy], fun _ _ => by simp [toy]⟩

private theorem toy_reward_mem (s : Unit) (a : Bool) : toy.reward s a ∈ Set.Icc 0 1 := by
  cases a <;> simp [toy]

-- The game of an MDP has the MDP as its agent's MDP.
example : (ofMDP toy toy_stochastic 1 toy_reward_mem).agentMDP = toy := rfl

-- Its adversary's payoff is the bound minus the agent's payoff.
example (a : Bool) :
    (ofMDP toy toy_stochastic 1 toy_reward_mem).adversaryReward () (a, PUnit.unit) =
      1 - toy.reward () a :=
  rfl

-- The adversary's only action is added to every step of a history of the MDP.
example : withDefault (B := PUnit) 1 ((), true, ()) = ((), (true, PUnit.unit), ()) := rfl

-- The induced policy reads the payoffs that the game records: after a step that paid the agent
-- `1`, which in `toy` is the action `true`, this agent policy plays `false`.
private noncomputable def afterWin : Policy Unit Bool PUnit Bool
  | 0, _ => PMF.pure true
  | _ + 1, h => PMF.pure (if h.2.1.2.1 = 1 then false else true)

example :
    ((ofMDP toy toy_stochastic 1 toy_reward_mem).mdpPolicy afterWin).actionLaw 1 ((), true, ()) =
      PMF.pure false := by
  simp [mdpPolicy, afterWin, withPayoffs, withDefault, ofMDP, toy]

example :
    ((ofMDP toy toy_stochastic 1 toy_reward_mem).mdpPolicy afterWin).actionLaw 1 ((), false, ()) =
      PMF.pure true := by
  simp [mdpPolicy, afterWin, withPayoffs, withDefault, ofMDP, toy]

-- Every history-dependent policy `σ` of the MDP is induced by an agent policy, whose guaranteed
-- values are the average expected payoffs of `σ`.
example (σ : HistoryPolicy (fun _ : Unit => (Set.univ : Set Bool))) (T : ℕ+) :
    ∃ π : Policy Unit Bool PUnit Bool,
      (ofMDP toy toy_stochastic 1 toy_reward_mem).mdpPolicy π = σ ∧
        (ofMDP toy toy_stochastic 1 toy_reward_mem).guaranteedValue () π T =
          (∑ t ∈ Finset.range T, HistoryPolicy.expectedReward toy toy_stochastic σ () t) /
            (T : ℕ) :=
  let ⟨_, π, hπσ, hπ⟩ := exists_policy_ofMDP toy toy_stochastic 1 toy_reward_mem σ
  ⟨π, hπσ, (hπ () T).2⟩

-- With a single adversary action, every adversary policy gives the guaranteed value.
example (π : Policy Unit Bool PUnit Bool) (ρ : Policy Unit Bool PUnit PUnit) (T : ℕ+) :
    (ofMDP toy toy_stochastic 1 toy_reward_mem).averageValue () π ρ T =
      (ofMDP toy toy_stochastic 1 toy_reward_mem).guaranteedValue () π T :=
  ((ofMDP toy toy_stochastic 1 toy_reward_mem).guaranteedValue_eq_agentMDP () π T).1 ρ

end Cslib.Algorithms.Lean.MarkovDecision
