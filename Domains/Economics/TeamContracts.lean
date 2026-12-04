/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ExpectedUtility.VonNeumannMorgenstern
public import MathlibExt.GameTheory.StrategicGame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Team contracts with binary effort and binary outcomes

An effort profile assigns each agent their own Boolean action. In a unilateral deviation only
one agent's action changes, unlike a single agent choosing an entire bundle of actions. A
contract pays for the observed outcome, not for effort. We minimize payments for a specified
pure Nash profile, not over all profiles. The resulting contract need not make the target the
only equilibrium.

## Main results

* `Model.isNash_successOnly_iff` checks both the active and inactive agents' incentives.
* `Model.isLeast_wage` gives the least nonnegative wage at every outcome for a feasible target
  with nonnegative active marginals.
* `Model.profit_marginalBonus_additive` specializes the fixed-target profit to additive success.

## References

* M. Babaioff, J. Chuang and M. Feldman, *Incentives in Peer-to-Peer Systems*, in
  *Algorithmic Game Theory* (2007), §23.6, Claims 23.4–23.5.
* P. Dütting, M. Feldman and I. Talgam-Cohen, *Algorithmic Contract Theory: A Survey*, §5.3.
* P. Dütting, T. Ezra, M. Feldman and T. Kesselheim, *Multi-Agent Contracts*, Proposition 2.1.
* M. Babaioff, M. Feldman, N. Nisan and E. Winter, *Combinatorial agency*, Observation 2.4.
-/

@[expose] public section

namespace Domains.Economics.TeamContracts

open Convexity MathlibExt.Economics.ExpectedUtility
open scoped BigOperators

/-- High effort costs `cost i`; low effort is free. Each profile gives a valid Bernoulli law. -/
structure Model (ι : Type*) where
  /-- Probability of project success, conditional on the whole effort profile. -/
  success : (ι → Bool) → ℝ
  /-- Success probabilities are nonnegative. -/
  success_nonneg : ∀ a, 0 ≤ success a
  /-- Success probabilities are at most one. -/
  success_le_one : ∀ a, success a ≤ 1
  /-- The real cost of exerting effort. -/
  cost : ι → ℝ
  /-- Low effort costs nothing; high effort does not have a negative cost. -/
  cost_nonneg : ∀ i, 0 ≤ cost i

/-- Limited liability requires nonnegative wages in both outcome states for every agent. -/
def LimitedLiability {ι : Type*} (w : ι → Bool → ℝ) : Prop := ∀ i o, 0 ≤ w i o

/-- A success-only contract pays the bonus on success and zero on failure. -/
def successOnly {ι : Type*} (b : ι → ℝ) (i : ι) (o : Bool) : ℝ := if o then b i else 0

namespace Model

/-- The conditional law on the observable success and failure outcomes. -/
noncomputable def law {ι : Type*} (M : Model ι) (a : ι → Bool) : StdSimplex ℝ Bool :=
  mix (M.success a) (M.success_nonneg a) (M.success_le_one a)
    (StdSimplex.single true) (StdSimplex.single false)

/-- The expected wage for agent `i` at the given profile. -/
noncomputable def payment {ι : Type*} (M : Model ι) (w : ι → Bool → ℝ) (a : ι → Bool) (i : ι) : ℝ :=
  expectedUtility (w i) (M.law a)

/-- The expected wage is the success/failure probability-weighted sum. -/
theorem payment_eq {ι : Type*} (M : Model ι) (w : ι → Bool → ℝ) (a : ι → Bool) (i : ι) :
    M.payment w a i = M.success a * w i true + (1 - M.success a) * w i false := by
  unfold payment law
  rw [expectedUtility_mix, expectedUtility_single, expectedUtility_single]

/-- Net expected wage, less the cost only when this agent exerts effort. -/
noncomputable def utility {ι : Type*} (M : Model ι) (w : ι → Bool → ℝ) (a : ι → Bool) (i : ι) : ℝ :=
  M.payment w a i - if a i then M.cost i else 0

/-- The gain in success probability from high effort, holding everyone else's actions fixed. -/
def marginal {ι : Type*} (M : Model ι) [DecidableEq ι] (a : ι → Bool) (i : ι) : ℝ :=
  M.success (Function.update a i true) - M.success (Function.update a i false)

/-- The private gain from high effort is the wage spread times marginal success, less cost. -/
theorem utility_update_true_sub_false {ι : Type*} (M : Model ι) [DecidableEq ι] (w : ι → Bool → ℝ)
    (a : ι → Bool) (i : ι) :
    M.utility w (Function.update a i true) i - M.utility w (Function.update a i false) i =
      (w i true - w i false) * M.marginal a i - M.cost i := by
  simp [utility, payment_eq, marginal]
  ring

/-- The candidate bonus is cost divided by marginal success for an active agent with positive
marginal success, and zero otherwise. Feasibility must be checked separately. -/
noncomputable def marginalBonus {ι : Type*} (M : Model ι)
    [DecidableEq ι] (a : ι → Bool) (i : ι) : ℝ :=
  if a i = true ∧ 0 < M.marginal a i then M.cost i / M.marginal a i else 0

/-- The candidate's active bonus is the cost-to-marginal-success ratio. -/
theorem marginalBonus_of_active {ι : Type*} (M : Model ι) [DecidableEq ι] {a : ι → Bool} {i : ι}
    (hi : a i = true) (h : 0 < M.marginal a i) :
    M.marginalBonus a i = M.cost i / M.marginal a i := ite_eq_left ⟨hi, h⟩

/-- The candidate pays an inactive agent nothing. -/
@[simp] theorem marginalBonus_of_inactive {ι : Type*} (M : Model ι)
    [DecidableEq ι] {a : ι → Bool} {i : ι}
    (hi : a i = false) : M.marginalBonus a i = 0 := by
  simp [marginalBonus, hi]

/-- Candidate bonuses always satisfy nonnegativity, even when the target is infeasible. -/
theorem marginalBonus_nonneg {ι : Type*} (M : Model ι) [DecidableEq ι] (a : ι → Bool) (i : ι) :
    0 ≤ M.marginalBonus a i := by
  unfold marginalBonus
  split
  · rename_i h
    exact div_nonneg (M.cost_nonneg i) h.2.le
  · exact le_rfl

/-- The principal's expected payoff with success reward `r` and zero failure reward. -/
noncomputable def profit {ι : Type*} (M : Model ι)
    [Fintype ι] (r : ℝ) (w : ι → Bool → ℝ) (a : ι → Bool) : ℝ :=
  M.success a * r - ∑ i, M.payment w a i

/-- For success-only wages, the principal earns the reward net of bonuses only on success. -/
theorem profit_successOnly {ι : Type*} (M : Model ι)
    [Fintype ι] (r : ℝ) (b : ι → ℝ) (a : ι → Bool) :
    M.profit r (successOnly b) a = M.success a * (r - ∑ i, b i) := by
  simp [profit, payment_eq, successOnly, ← Finset.mul_sum, mul_sub]

/-- In an additive technology, an agent's marginal success is their own weight,
regardless of the profile or baseline probability. -/
theorem marginal_eq_weight {ι : Type*} (M : Model ι)
    [DecidableEq ι] [Fintype ι] (base : ℝ) (weight : ι → ℝ)
    (hadd : ∀ a, M.success a = base + ∑ j, if a j then weight j else 0)
    (a : ι → Bool) (i : ι) : M.marginal a i = weight i := by
  unfold marginal
  rw [hadd, hadd, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Function.update_of_ne hji]
  · simp

/-- The strategic-form game played by agents after the outcome-only contract is fixed. -/
noncomputable def game {ι : Type*} (M : Model ι)
    (w : ι → Bool → ℝ) : MathlibExt.GameTheory.StrategicGame ι (fun _ => Bool)
    where
  payoff i a := M.utility w a i
  strategy_nonempty _ := ⟨false⟩

/-- The Nash inequalities at the target for both working and shirking agents. -/
theorem isNash_iff_marginal {ι : Type*} (M : Model ι)
    [DecidableEq ι] (w : ι → Bool → ℝ) (a : ι → Bool) :
    (M.game w).IsNash a ↔ ∀ i,
      if a i then M.cost i ≤ (w i true - w i false) * M.marginal a i
      else (w i true - w i false) * M.marginal a i ≤ M.cost i := by
  change (∀ (i : ι) (t : Bool), M.utility w (Function.update a i t) i ≤
    M.utility w (Function.update a i (a i)) i) ↔ _
  refine forall_congr' fun i => ?_
  have hd := M.utility_update_true_sub_false w a i
  cases a i
  · simp only [Bool.forall_bool, Std.le_refl, true_and, Bool.false_eq_true, ↓reduceIte]
    constructor <;> intro h <;> linarith
  · simp only [Bool.forall_bool, Std.le_refl, and_true, ↓reduceIte]
    constructor <;> intro h <;> linarith

/-- Success-only bonuses are multiplied by the individual's marginal success in the Nash test. -/
theorem isNash_successOnly_iff {ι : Type*} (M : Model ι)
    [DecidableEq ι] (b : ι → ℝ) (a : ι → Bool) :
    (M.game (successOnly b)).IsNash a ↔ ∀ i,
      if a i then M.cost i ≤ b i * M.marginal a i else b i * M.marginal a i ≤ M.cost i := by
  simp [isNash_iff_marginal, successOnly]

/-- The candidate supports the target as a pure Nash equilibrium whenever each active agent has
positive marginal success or zero effort cost. Inactive agents are paid zero. -/
theorem marginalBonus_isNash {ι : Type*} (M : Model ι) [DecidableEq ι] {a : ι → Bool}
    (h : ∀ i, a i = true → 0 < M.marginal a i ∨ M.cost i = 0) :
    (M.game (successOnly (M.marginalBonus a))).IsNash a := by
  refine (M.isNash_successOnly_iff _ a).2 fun i => ?_
  cases hi : a i
  · simpa [hi] using M.cost_nonneg i
  · simp only [↓reduceIte]
    rcases h i hi with hp | hc
    · rw [M.marginalBonus_of_active hi hp, div_mul_cancel₀ _ hp.ne']
    · simp [marginalBonus, hc]

/-- A positive-cost active agent with zero marginal success rules out every outcome-only
contract, even if negative wages are allowed. -/
theorem not_isNash_of_zero_marginal {ι : Type*} (M : Model ι)
    [DecidableEq ι] {w : ι → Bool → ℝ} {a : ι → Bool}
    {i : ι} (hi : a i = true) (hzero : M.marginal a i = 0) (hc : 0 < M.cost i) :
    ¬ (M.game w).IsNash a := by
  intro h
  have hh := (M.isNash_iff_marginal w a).1 h i
  exact hc.not_ge (by simpa [hi, hzero] using hh)

/-- The marginal-bonus contract is limited-liability, regardless of target feasibility. -/
theorem marginalBonus_limitedLiability {ι : Type*} (M : Model ι) [DecidableEq ι] (a : ι → Bool) :
    LimitedLiability (successOnly (M.marginalBonus a)) := by
  intro i o
  cases o <;> simp [successOnly, M.marginalBonus_nonneg]

/-- Among nonnegative wage schedules supporting the target, the candidate pays no more to any
agent in either outcome, including schedules that pay on failure. -/
theorem marginalBonus_le_wage {ι : Type*} (M : Model ι)
    [DecidableEq ι] {w : ι → Bool → ℝ} {a : ι → Bool}
    (hw : LimitedLiability w) (ha : (M.game w).IsNash a) (i : ι) (o : Bool) :
    successOnly (M.marginalBonus a) i o ≤ w i o := by
  cases o
  · simpa [successOnly] using hw i false
  · simp only [successOnly, ↓reduceIte]
    by_cases h : a i = true ∧ 0 < M.marginal a i
    · have hi : M.cost i ≤ (w i true - w i false) * M.marginal a i := by
        simpa only [h.1, ↓reduceIte] using (M.isNash_iff_marginal w a).1 ha i
      rw [M.marginalBonus_of_active h.1 h.2, div_le_iff₀ h.2]
      exact hi.trans (mul_le_mul_of_nonneg_right (sub_le_self _ (hw i false)) h.2.le)
    · simpa [marginalBonus, h] using hw i true

/-- The marginal-bonus schedule is the pointwise least limited-liability contract supporting
the target whenever each active agent has positive marginal success or zero effort cost. -/
theorem isLeast_wage {ι : Type*} (M : Model ι) [DecidableEq ι] {a : ι → Bool}
    (h : ∀ i, a i = true → 0 < M.marginal a i ∨ M.cost i = 0) :
    IsLeast {w | LimitedLiability w ∧ (M.game w).IsNash a}
      (successOnly (M.marginalBonus a)) :=
  ⟨⟨M.marginalBonus_limitedLiability a, M.marginalBonus_isNash h⟩,
    fun _ hw i o => M.marginalBonus_le_wage hw.1 hw.2 i o⟩

/-- Under nonnegative active marginals, a target is feasible exactly when every active agent
has positive marginal success or zero cost. -/
theorem exists_limitedLiability_isNash_iff {ι : Type*} (M : Model ι) [DecidableEq ι] (a : ι → Bool)
    (hmono : ∀ i, a i = true → 0 ≤ M.marginal a i) :
    (∃ w, LimitedLiability w ∧ (M.game w).IsNash a) ↔
      ∀ i, a i = true → 0 < M.marginal a i ∨ M.cost i = 0 := by
  constructor
  · rintro ⟨w, _, hw⟩ i hi
    rcases (hmono i hi).lt_or_eq with hp | hp
    · exact Or.inl hp
    · refine Or.inr ((M.cost_nonneg i).antisymm' (le_of_not_gt fun hc => ?_))
      exact M.not_isNash_of_zero_marginal hi hp.symm hc hw
  · intro h
    exact ⟨_, M.marginalBonus_limitedLiability a, M.marginalBonus_isNash h⟩

/-- For a fixed Nash target, the marginal-bonus schedule gives at least as much expected profit
at that profile as any limited-liability contract supporting it. The candidate's feasibility
is a separate conclusion of `marginalBonus_isNash`. -/
theorem profit_le_marginalBonus {ι : Type*} (M : Model ι) [DecidableEq ι] [Fintype ι] (r : ℝ)
    {w : ι → Bool → ℝ} {a : ι → Bool} (hw : LimitedLiability w) (ha : (M.game w).IsNash a) :
    M.profit r w a ≤ M.profit r (successOnly (M.marginalBonus a)) a := by
  unfold profit
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro i _
  rw [payment_eq, payment_eq]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (M.marginalBonus_le_wage hw ha i true) (M.success_nonneg a))
    (mul_le_mul_of_nonneg_left (M.marginalBonus_le_wage hw ha i false)
      (sub_nonneg.2 (M.success_le_one a)))

/-- In the additive case, each Nash incentive test uses a fixed weight independent of what
other agents do. The presence of multiple agents still requires separate Nash inequalities. -/
theorem isNash_successOnly_iff_additive {ι : Type*} (M : Model ι)
    [DecidableEq ι] [Fintype ι] (base : ℝ)
    (weight : ι → ℝ) (hadd : ∀ a, M.success a = base + ∑ i, if a i then weight i else 0)
    (b : ι → ℝ) (a : ι → Bool) :
    (M.game (successOnly b)).IsNash a ↔ ∀ i,
      if a i then M.cost i ≤ b i * weight i else b i * weight i ≤ M.cost i := by
  simp only [isNash_successOnly_iff, M.marginal_eq_weight base weight hadd]

/-- With zero baseline, unit reward and positive active weights, the optimal payoff at the
specified target is its total weight times one minus the sum of its cost-to-weight ratios. -/
theorem profit_marginalBonus_additive {ι : Type*} (M : Model ι) [DecidableEq ι] [Fintype ι]
    (weight : ι → ℝ) (hadd : ∀ a, M.success a = ∑ i, if a i then weight i else 0)
    (a : ι → Bool) (hpos : ∀ i, a i = true → 0 < weight i) :
    M.profit 1 (successOnly (M.marginalBonus a)) a =
      (1 - ∑ i, if a i then M.cost i / weight i else 0) *
        ∑ i, if a i then weight i else 0 := by
  have hadd' (z : ι → Bool) : M.success z = 0 + ∑ i, if z i then weight i else 0 := by
    simpa only [zero_add] using hadd z
  have hsum : (∑ i, M.marginalBonus a i) = ∑ i, if a i then M.cost i / weight i else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : a i = true
    · simp [marginalBonus, hi, M.marginal_eq_weight 0 weight hadd', hpos i hi]
    · simp [marginalBonus, hi]
  rw [profit_successOnly, hadd a, hsum, mul_comm]

/-- A principal-favored profile is a pure Nash equilibrium attaining the greatest principal
profit among the pure Nash equilibria of the fixed contract. -/
def PrincipalFavored {ι : Type*} (M : Model ι)
    [DecidableEq ι] [Fintype ι] (r : ℝ) (w : ι → Bool → ℝ)
    (a : ι → Bool) : Prop :=
  (M.game w).IsNash a ∧ ∀ z, (M.game w).IsNash z → M.profit r w z ≤ M.profit r w a

end Model

end Domains.Economics.TeamContracts
