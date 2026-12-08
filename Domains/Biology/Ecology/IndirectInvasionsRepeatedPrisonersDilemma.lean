/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.IteratedGamePureStrategy
public import Domains.Biology.Ecology.ZeroDeterminantStrategyMarginals
public import MathlibExt.GameTheory.IndirectInvasion
import Mathlib.Tactic.FinCases

/-!
# Indirect invasions in the repeated prisoner's dilemma

Two players repeat a prisoner's dilemma with stage payoffs `T > R > P > S`: `R` for mutual
cooperation, `S` for cooperating against a defector, `T` for defecting against a cooperator and
`P` for mutual defection. A pure strategy maps every history of earlier outcomes to an action
(`IteratedGamePureStrategy.IsPure`), and `payoff R S T P δ a b` is the normalized discounted
payoff of the pure strategy `a` against the pure strategy `b`. With this payoff the pure
strategies form a symmetric game, and the notions of
`MathlibExt.GameTheory.EvolutionaryGame` apply to it: Nash equilibria, evolutionarily stable
strategies, neutral mutants, neutrally stable strategies and robustness against indirect
invasions.

`indirect_invasions_repeated_prisoners_dilemma` states and proves the results of García and van
Veelen (2018), Section 2.2 and Figure 1: the inclusions among the four notions, that no pure
strategy is evolutionarily stable (for every `δ`), that from every Nash equilibrium a neutral
mutant opens the way to a strategy that could not invade the equilibrium but invades the mutant,
so that no strategy is robust against indirect invasions (for `(P - S) / (R - S) < δ < 1`), and
that there are infinitely many neutrally stable strategies, and so Nash equilibria, with
infinitely many levels of cooperation (for `(T - R) / (T - P) < δ < 1`).

## Main definitions

* `payoff R S T P δ a b`: the payoff of the pure strategy `a` against the pure strategy `b`.

## Main results

* `indirect_invasions_repeated_prisoners_dilemma`: the statement above.
* `tit_for_tat_indirect_invasion`: the source's example of an indirect invasion. Always-cooperate
  is a neutral mutant of tit-for-tat; if `T - R < δ (T - P)` and `δ < 1`, always-defect cannot
  invade tit-for-tat but invades a population of tit-for-tat and enough always-cooperate; and for
  `0 ≤ δ < 1` tit-for-tat is a Nash equilibrium exactly when `T - R ≤ δ (T - P)` and
  `T - R ≤ δ (R - S)`, so for all `δ` close to `1` exactly when `T + S < 2 R`.

## Implementation notes

* `isNeutralMutant_of_agree`: a pure strategy that acts as the resident after every history of
  the resident's play against itself is a neutral mutant of the resident.
* The proofs use the strategies `flipCD` (the resident with its action changed after the one-round
  history `CD`), `offPathCooperator` (the resident on its own play, cooperating after every other
  history), `exploiter k` (defect in rounds `0, …, k`, then cooperate forever if the co-player
  cooperated in round `k`), `allC` (always cooperate) and `delayedGrim k` (defect in rounds
  `0, …, k - 1`, cooperate from round `k` on, and defect forever once the co-player departs from
  this).
* `isNeutrallyStable_delayedGrim` and `discountedDist_delayedGrim_zero` give the neutrally stable
  strategies and their levels of cooperation, and `exists_path_out` the path out of a Nash
  equilibrium; the thresholds on `δ` are derived here.
* `payoff_le_of_tft` bounds the payoff of every pure strategy against tit-for-tat (`tft`, the
  memory-one strategy `(1, 0, 1, 0; 1)`) by a telescoping sum. Always-defect and the strategy
  that defects in the even rounds and cooperates in the odd ones (`payoff_alternator_tft`) show
  that its two conditions are needed.

## References

* J. García and M. van Veelen, "No Strategy Can Win in the Repeated Prisoner's Dilemma: Linking
  Game Theory and Computer Simulations", Frontiers in Robotics and AI 5 (2018) 102, Section 2.2
  (the equilibrium notions, their results for the repeated prisoner's dilemma, and Figure 1),
  Section 3.1 (the strategy set and `T > R > P > S`), Section 3.3 (Eq. (1), the normalized
  payoff, and Figure 3A: tit-for-tat, always-cooperate and always-defect) and Section 5.1 (the
  sets `SW`, `SE`, `SB` and indirect invasions); <https://doi.org/10.3389/frobt.2018.00102>.
-/

@[expose] public section

namespace Domains.Biology.Ecology.IndirectInvasionsRepeatedPrisonersDilemma

open Finset
open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted
open Domains.Biology.Ecology.IteratedGameMeanDistribution
open Domains.Biology.Ecology.IteratedGamePureStrategy
open Domains.Biology.Ecology.ZeroDeterminantStrategyMarginals
open MathlibExt.GameTheory MathlibExt.GameTheory.EvolutionaryGame

/- Always cooperate. -/
noncomputable def allC : Strategy :=
  ofAction fun _ _ => True

/-- **Payoff of a pure strategy in the repeated prisoner's dilemma.** For stage payoffs `R`, `S`,
`T`, `P`, a real `δ` and pure strategies `a` and `b`, `payoff R S T P δ a b` is
`discountedDist a b δ ⬝ᵥ (R, S, T, P)`. Here `(R, S, T, P) = payoffX R S T P` lists player I's
stage payoffs for the outcomes `CC`, `CD`, `DC`, `DD`, and
`discountedDist a b δ o = (1 - δ) ∑' t, δ ^ t v(t) o`, where `v(t) = outcomeDist a b t` is the
distribution of the outcome of round `t` when player I uses `a` and player II uses `b`, and `∑'`
is Mathlib's sum, which is `0` for a family that is not summable.

Source: J. García and M. van Veelen, Frontiers in Robotics and AI 5 (2018) 102, Section 3.3,
Eq. (1), the normalized payoff `Π(S, T) = (1 - δ) ∑_{t ≥ 1} δ ^ (t - 1) π(a_t)` of `S` against
`T`, with rounds counted from `1` there and from `0` here, and Section 3.1 (the stage payoffs);
the form `discountedDist a b δ ⬝ᵥ payoffX R S T P` is derived here. -/
noncomputable def payoff (R S T P δ : ℝ) (a b : PureStrategy) : ℝ :=
  discountedDist a.1 b.1 δ ⬝ᵥ payoffX R S T P

variable {R S T P : ℝ}

/-! ### Payoffs of pure strategies -/

/- For `0 ≤ δ < 1`, the payoff is the normalized discounted sum of the stage payoffs along the
play. -/
theorem payoff_eq {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (a b : PureStrategy) :
    payoff R S T P δ a b = (1 - δ) * ∑' t, δ ^ t * payoffX R S T P (play a.1 b.1 t) :=
  dotProduct_discountedDist_of_isPure a.2 b.2 hδ₀ hδ₁ _

/- Two pairs of pure strategies with the same play have the same payoff, for every `δ`. -/
theorem payoff_eq_of_play_eq {a b c d : PureStrategy} (h : play c.1 d.1 = play a.1 b.1)
    (δ : ℝ) : payoff R S T P δ c d = payoff R S T P δ a b := by
  unfold payoff
  rw [discountedDist_eq_of_play_eq a.2 b.2 c.2 d.2 h]

/- Player I's stage payoffs are bounded by `|R| + |S| + |T| + |P|`. -/
private theorem abs_payoffX_le (o : Fin 4) : |payoffX R S T P o| ≤ |R| + |S| + |T| + |P| := by
  fin_cases o <;> simp [payoffX] <;>
    linarith [abs_nonneg R, abs_nonneg S, abs_nonneg T, abs_nonneg P]

/- When the co-player cooperates, player I's stage payoff is at least `R`, given `R ≤ T`. -/
private theorem le_payoffX_of_coop (hRT : R ≤ T) {o : Fin 4} (ho : o = 0 ∨ o = 2) :
    R ≤ payoffX R S T P o := by
  rcases ho with rfl | rfl <;> simp [payoffX, hRT]

/- When the co-player defects, player I's stage payoff is at most `P`, given `S ≤ P`. -/
private theorem payoffX_le_of_defect (hSP : S ≤ P) {o : Fin 4} (ho : o = 1 ∨ o = 3) :
    payoffX R S T P o ≤ P := by
  rcases ho with rfl | rfl <;> simp [payoffX, hSP]

/- After mutual cooperation or mutual defection, player I's stage payoff lies between `P` and
`R`, given `P ≤ R`. -/
private theorem payoffX_mem_of_self (hPR : P ≤ R) {o : Fin 4} (ho : o = 0 ∨ o = 3) :
    P ≤ payoffX R S T P o ∧ payoffX R S T P o ≤ R := by
  rcases ho with rfl | rfl <;> simp [payoffX, hPR]

/- For `0 ≤ δ < 1` and `|u t|, |v t| ≤ M`: if `u` and `v` agree before round `k`,
`a ≤ u k - v k` and `b ≤ u t - v t` for every `t > k`, then the normalized discounted sums differ
by at least `δ ^ k ((1 - δ) a + δ b)`. -/
private theorem le_discounted_sub {δ M a b : ℝ} {u v : ℕ → ℝ} {k : ℕ} (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ < 1) (hu : ∀ t, |u t| ≤ M) (hv : ∀ t, |v t| ≤ M) (hlt : ∀ t < k, u t = v t)
    (hk : a ≤ u k - v k) (hgt : ∀ t, k < t → b ≤ u t - v t) :
    δ ^ k * ((1 - δ) * a + δ * b) ≤
      (1 - δ) * ∑' t, δ ^ t * u t - (1 - δ) * ∑' t, δ ^ t * v t := by
  have hsu := MathlibExt.DiscountedSum.summable_discounted hδ₀ hδ₁ hu
  have hsv := MathlibExt.DiscountedSum.summable_discounted hδ₀ hδ₁ hv
  have hsw : Summable fun t => δ ^ t * (u t - v t) := by
    simpa [mul_sub] using hsu.sub hsv
  have hdiff : ∑' t, δ ^ t * u t - ∑' t, δ ^ t * v t = ∑' t, δ ^ t * (u t - v t) := by
    rw [← hsu.tsum_sub hsv]
    congr 1
    funext t
    ring
  have hfin : ∑ t ∈ range (k + 1), δ ^ t * (u t - v t) = δ ^ k * (u k - v k) := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun t ht => by
      rw [hlt t (Finset.mem_range.1 ht), sub_self, mul_zero], zero_add]
  have hgeo : HasSum (fun t => δ ^ (t + (k + 1)) * b) (δ ^ (k + 1) * b * (1 - δ)⁻¹) := by
    have := (hasSum_geometric_of_lt_one hδ₀ hδ₁).mul_left (δ ^ (k + 1) * b)
    convert this using 2 with t
    ring
  have htail : δ ^ (k + 1) * b * (1 - δ)⁻¹ ≤
      ∑' t, δ ^ (t + (k + 1)) * (u (t + (k + 1)) - v (t + (k + 1))) := by
    rw [← hgeo.tsum_eq]
    refine Summable.tsum_le_tsum (fun t => ?_) hgeo.summable
      ((summable_nat_add_iff (k + 1)).2 hsw)
    exact mul_le_mul_of_nonneg_left (hgt _ (by omega)) (pow_nonneg hδ₀ _)
  have h1δ : 0 < 1 - δ := by linarith
  have hk' : δ ^ k * a ≤ δ ^ k * (u k - v k) := mul_le_mul_of_nonneg_left hk (pow_nonneg hδ₀ _)
  rw [← mul_sub, hdiff, ← hsw.sum_add_tsum_nat_add (k + 1), hfin]
  calc δ ^ k * ((1 - δ) * a + δ * b)
      = (1 - δ) * (δ ^ k * a) + (1 - δ) * (δ ^ (k + 1) * b * (1 - δ)⁻¹) := by
        field_simp
        ring
    _ ≤ (1 - δ) * (δ ^ k * (u k - v k)) +
        (1 - δ) * ∑' t, δ ^ (t + (k + 1)) * (u (t + (k + 1)) - v (t + (k + 1))) := by
        gcongr
    _ = (1 - δ) * (δ ^ k * (u k - v k) +
        ∑' t, δ ^ (t + (k + 1)) * (u (t + (k + 1)) - v (t + (k + 1)))) := by ring

/- For `0 ≤ δ < 1` and two plays that agree before round `k`: a lower bound on the difference of
the payoffs. -/
private theorem le_payoff_sub {δ a b : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) {p q r s : PureStrategy}
    {k : ℕ} (hlt : ∀ t < k, play p.1 q.1 t = play r.1 s.1 t)
    (hk : a ≤ payoffX R S T P (play p.1 q.1 k) - payoffX R S T P (play r.1 s.1 k))
    (hgt : ∀ t, k < t →
      b ≤ payoffX R S T P (play p.1 q.1 t) - payoffX R S T P (play r.1 s.1 t)) :
    δ ^ k * ((1 - δ) * a + δ * b) ≤ payoff R S T P δ p q - payoff R S T P δ r s := by
  rw [payoff_eq hδ₀ hδ₁, payoff_eq hδ₀ hδ₁]
  exact le_discounted_sub hδ₀ hδ₁ (fun t => abs_payoffX_le _) (fun t => abs_payoffX_le _)
    (fun t ht => by rw [hlt t ht]) hk hgt

/- For `0 ≤ δ < 1` and two plays that agree before round `k`: an upper bound on the difference of
the payoffs. -/
private theorem payoff_sub_le {δ a b : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) {p q r s : PureStrategy}
    {k : ℕ} (hlt : ∀ t < k, play p.1 q.1 t = play r.1 s.1 t)
    (hk : payoffX R S T P (play p.1 q.1 k) - payoffX R S T P (play r.1 s.1 k) ≤ a)
    (hgt : ∀ t, k < t →
      payoffX R S T P (play p.1 q.1 t) - payoffX R S T P (play r.1 s.1 t) ≤ b) :
    payoff R S T P δ p q - payoff R S T P δ r s ≤ δ ^ k * ((1 - δ) * a + δ * b) := by
  have := le_payoff_sub (R := R) (S := S) (T := T) (P := P) (a := -a) (b := -b) hδ₀ hδ₁
    (p := r) (q := s) (r := p) (s := q) (fun t ht => (hlt t ht).symm) (by linarith)
    (fun t ht => by linarith [hgt t ht])
  linarith

/-! ### Neutral mutants that differ only off the play -/

/- A pure strategy that acts as `a` after every history of the play of `a` against itself is a
neutral mutant of `a`, for every `δ`. -/
theorem isNeutralMutant_of_agree {a a' : PureStrategy}
    (h : ∀ t, a'.1.coop t (fun i : Fin t => play a.1 a.1 i) =
      a.1.coop t (fun i : Fin t => play a.1 a.1 i)) (δ : ℝ) :
    IsNeutralMutant (payoff R S T P δ) a a' := by
  obtain ⟨h₁, h₂, h₃⟩ := play_of_agree h
  exact ⟨payoff_eq_of_play_eq h₁ δ,
    (payoff_eq_of_play_eq (c := a') (d := a') h₃ δ).trans
      (payoff_eq_of_play_eq (c := a) (d := a') h₂ δ).symm⟩

/-! ### No evolutionarily stable strategy -/

/- The strategy `σ` with its action changed after the one-round history `CD` only. -/
noncomputable def flipCD (σ : Strategy) : Strategy :=
  ofAction fun t h => if t = 1 ∧ h = (fun _ => 1) then σ.coop t h ≠ 1 else σ.coop t h = 1

/- No pure strategy is evolutionarily stable, for every `δ`: changing its action after the
one-round history `CD`, which its play against itself never reaches, gives a neutral mutant. -/
theorem not_isEvolutionarilyStable (δ : ℝ) (a : PureStrategy) :
    ¬ IsEvolutionarilyStable (payoff R S T P δ) a := by
  let a' : PureStrategy := ⟨flipCD a.1, isPure_ofAction _⟩
  have hoff : ∀ t, ¬ (t = 1 ∧ (fun i : Fin t => play a.1 a.1 i) = fun _ => 1) := by
    rintro t ⟨rfl, h⟩
    have := congrFun h 0
    rcases play_self a.1 0 with h0 | h0 <;> simp_all
  have hagree : ∀ t, a'.1.coop t (fun i : Fin t => play a.1 a.1 i) =
      a.1.coop t (fun i : Fin t => play a.1 a.1 i) := fun t =>
    (IsPure.coop_eq_coop_iff a'.2 a.2).2 (by
      rw [show a'.1 = flipCD a.1 from rfl, flipCD, ofAction_coop_eq_one_iff, ite_eq_right (hoff t)])
  refine not_isEvolutionarilyStable_of_isNeutralMutant (isNeutralMutant_of_agree hagree δ) ?_
  intro heq
  have hc : (flipCD a.1).coop 1 (fun _ => 1) = a.1.coop 1 (fun _ => 1) := by
    rw [show flipCD a.1 = a'.1 from rfl, heq]
  have h1 := ofAction_coop_eq_one_iff (c := fun t h =>
    if t = 1 ∧ h = (fun _ => 1) then a.1.coop t h ≠ 1 else a.1.coop t h = 1)
    (t := 1) (h := fun _ => 1)
  simp only [and_self, ite_true] at h1
  rw [show ofAction _ = flipCD a.1 from rfl, hc] at h1
  tauto

/-! ### A path out of every Nash equilibrium -/

/- The strategy that acts as `σ` after the histories of the play of `σ` against itself and
cooperates after every other history. -/
noncomputable def offPathCooperator (σ : Strategy) : Strategy :=
  ofAction fun t h => h = (fun i : Fin t => play σ σ i) → σ.coop t h = 1

/- The strategy that defects in rounds `0, …, k` and afterwards cooperates if the co-player
cooperated in round `k`, and defects otherwise. -/
noncomputable def exploiter (k : ℕ) : Strategy :=
  ofAction fun t h => ∃ hk : k < t, h ⟨k, hk⟩ = 0 ∨ h ⟨k, hk⟩ = 2

/- `offPathCooperator σ` cooperates after a history of the play of `σ` against itself exactly
when `σ` does. -/
theorem offPathCooperator_coop_play_self_eq_one_iff (σ : Strategy) (t : ℕ) :
    (offPathCooperator σ).coop t (fun i : Fin t => play σ σ i) = 1 ↔
      σ.coop t (fun i : Fin t => play σ σ i) = 1 := by
  rw [offPathCooperator, ofAction_coop_eq_one_iff]
  exact ⟨fun h => h rfl, fun h _ => h⟩

/- `offPathCooperator σ` acts as `σ` after the histories of the play of `σ` against itself. -/
theorem offPathCooperator_coop_play_self {σ : Strategy} (hσ : IsPure σ) (t : ℕ) :
    (offPathCooperator σ).coop t (fun i : Fin t => play σ σ i) =
      σ.coop t (fun i : Fin t => play σ σ i) :=
  (IsPure.coop_eq_coop_iff (isPure_ofAction _) hσ).2
    (offPathCooperator_coop_play_self_eq_one_iff σ t)

/- `offPathCooperator σ` cooperates after every history off the play of `σ` against itself. -/
theorem offPathCooperator_coop_of_ne {σ : Strategy} {t : ℕ} {h : Fin t → Fin 4}
    (hh : h ≠ fun i : Fin t => play σ σ i) : (offPathCooperator σ).coop t h = 1 := by
  rw [offPathCooperator, ofAction_coop_eq_one_iff]
  exact fun h' => absurd h' hh

/- `exploiter k` defects in rounds `0, …, k`. -/
theorem exploiter_coop_ne_one {k t : ℕ} (ht : t ≤ k) (h : Fin t → Fin 4) :
    (exploiter k).coop t h ≠ 1 := by
  rw [exploiter, Ne, ofAction_coop_eq_one_iff]
  rintro ⟨hk, -⟩
  omega

/- After round `k`, `exploiter k` cooperates exactly when the co-player cooperated in round
`k`. -/
theorem exploiter_coop_eq_one_iff {k t : ℕ} (ht : k < t) (h : Fin t → Fin 4) :
    (exploiter k).coop t h = 1 ↔ h ⟨k, ht⟩ = 0 ∨ h ⟨k, ht⟩ = 2 := by
  rw [exploiter, ofAction_coop_eq_one_iff]
  exact ⟨fun ⟨_, h'⟩ => h', fun h' => ⟨ht, h'⟩⟩

/- When the play of `σ` against itself reaches mutual cooperation first in round `k`,
`exploiter k` against `offPathCooperator σ` ends in mutual defection before round `k`, in `DC` in
round `k`, and in mutual cooperation afterwards. -/
theorem play_exploiter_offPathCooperator {σ : Strategy} {k : ℕ} (hk : play σ σ k = 0)
    (hlt : ∀ t < k, play σ σ t = 3) :
    play (exploiter k) (offPathCooperator σ) =
      fun t => if t < k then 3 else if t = k then 2 else 0 := by
  refine play_eq_of_forall fun t => ?_
  rcases lt_or_ge k t with htk | htk
  · -- after round `k`: both cooperate
    have hne : (Equiv.swap 1 2 ∘ fun i : Fin t => if (i : ℕ) < k then (3 : Fin 4)
        else if (i : ℕ) = k then 2 else 0) ≠ fun i : Fin t => play σ σ i := by
      intro h
      have := congrFun h ⟨k, htk⟩
      simp [hk] at this
    simp only [show ¬ t < k by omega, show t ≠ k by omega, ite_false]
    refine outcome_eq_zero ((exploiter_coop_eq_one_iff htk _).2 (Or.inr (by simp)))
      (offPathCooperator_coop_of_ne hne)
  · -- up to round `k`: the history is the play of `σ` against itself
    have hpath : (fun i : Fin t => if (i : ℕ) < k then (3 : Fin 4)
        else if (i : ℕ) = k then 2 else 0) = fun i : Fin t => play σ σ i := by
      funext i
      simp [show (i : ℕ) < k by omega, hlt i (by omega)]
    rw [hpath]
    rcases lt_or_eq_of_le htk with htk | rfl
    · simp only [htk, ite_true]
      refine outcome_eq_three (exploiter_coop_ne_one htk.le _) ?_
      rw [swap_comp_play_self, Ne, offPathCooperator_coop_play_self_eq_one_iff,
        coop_play_self_eq_one_iff, hlt t htk]
      decide
    · simp only [lt_irrefl, ite_false, ite_true]
      refine outcome_eq_two (exploiter_coop_ne_one le_rfl _) ?_
      rw [swap_comp_play_self, offPathCooperator_coop_play_self_eq_one_iff,
        coop_play_self_eq_one_iff, hk]

/- When the play of `σ` against itself reaches mutual cooperation first in round `k`, `σ`
against `exploiter k` ends in mutual defection before round `k` and in `CD` in round `k`, and
`exploiter k` cooperates after round `k`. -/
theorem play_exploiter_right {σ : Strategy} {k : ℕ} (hk : play σ σ k = 0)
    (hlt : ∀ t < k, play σ σ t = 3) :
    (∀ t < k, play σ (exploiter k) t = 3) ∧ play σ (exploiter k) k = 1 ∧
      ∀ t, k < t → play σ (exploiter k) t = 0 ∨ play σ (exploiter k) t = 2 := by
  have h3 : ∀ t < k, play σ (exploiter k) t = 3 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht
      have hH : (fun i : Fin t => play σ (exploiter k) i) = fun i : Fin t => play σ σ i := by
        funext i
        rw [ih i i.isLt (by omega), hlt i (by omega)]
      rw [play_eq, hH]
      refine outcome_eq_three ?_ (exploiter_coop_ne_one ht.le _)
      rw [Ne, coop_play_self_eq_one_iff, hlt t ht]
      decide
  have hHk : (fun i : Fin k => play σ (exploiter k) i) = fun i : Fin k => play σ σ i := by
    funext i
    rw [h3 i i.isLt, hlt i i.isLt]
  have h1 : play σ (exploiter k) k = 1 := by
    rw [play_eq, hHk]
    exact outcome_eq_one ((coop_play_self_eq_one_iff σ k).2 hk) (exploiter_coop_ne_one le_rfl _)
  refine ⟨h3, h1, fun t ht => ?_⟩
  rw [play_eq, outcome_eq_zero_or_two_iff, exploiter_coop_eq_one_iff ht]
  right
  simp [h1]

/- `exploiter k` against itself ends every round in mutual defection. -/
theorem play_exploiter_self (k : ℕ) : play (exploiter k) (exploiter k) = fun _ => 3 := by
  refine play_eq_of_forall fun t => ?_
  have hsw : Equiv.swap 1 2 ∘ (fun _ : Fin t => (3 : Fin 4)) = fun _ => 3 :=
    swap_comp_eq_self fun _ => Or.inr rfl
  have hne : (exploiter k).coop t (fun _ : Fin t => (3 : Fin 4)) ≠ 1 := by
    rcases le_or_gt t k with ht | ht
    · exact exploiter_coop_ne_one ht _
    · rw [Ne, exploiter_coop_eq_one_iff ht]
      simp
  exact outcome_eq_three hne (by rw [hsw]; exact hne)

/- `allC` cooperates after every history. -/
theorem allC_coop (t : ℕ) (h : Fin t → Fin 4) : allC.coop t h = 1 :=
  ofAction_coop_eq_one_iff.2 trivial

/- When the play of `σ` against itself is mutual defection throughout, `allC` against
`offPathCooperator σ` ends in `CD` in round `0` and in mutual cooperation afterwards. -/
theorem play_allC_offPathCooperator {σ : Strategy} (h3 : ∀ t, play σ σ t = 3) :
    play allC (offPathCooperator σ) = fun t => if t = 0 then 1 else 0 := by
  refine play_eq_of_forall fun t => ?_
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [ite_true]
    refine outcome_eq_one (allC_coop _ _) ?_
    have hpath : (Equiv.swap 1 2 ∘ fun i : Fin 0 => ((if (i : ℕ) = 0 then 1 else 0) : Fin 4)) =
        fun i : Fin 0 => play σ σ i := Subsingleton.elim _ _
    rw [hpath, Ne, offPathCooperator_coop_play_self_eq_one_iff, coop_play_self_eq_one_iff, h3]
    decide
  · simp only [show t ≠ 0 by omega, ite_false]
    refine outcome_eq_zero (allC_coop _ _) (offPathCooperator_coop_of_ne ?_)
    intro h
    have := congrFun h ⟨0, ht⟩
    simp [h3] at this

/- When the play of `σ` against itself is mutual defection throughout, `σ` against `allC` ends in
`DC` in round `0`, and `allC` cooperates in every round. -/
theorem play_allC_right {σ : Strategy} (h3 : ∀ t, play σ σ t = 3) :
    play σ allC 0 = 2 ∧ ∀ t, play σ allC t = 0 ∨ play σ allC t = 2 := by
  refine ⟨?_, fun t => by rw [play_eq, outcome_eq_zero_or_two_iff]; exact allC_coop _ _⟩
  rw [play_eq]
  refine outcome_eq_two ?_ (allC_coop _ _)
  rw [show (fun i : Fin 0 => play σ allC i) = fun i : Fin 0 => play σ σ i from
    Subsingleton.elim _ _, Ne, coop_play_self_eq_one_iff, h3]
  decide

/- `allC` against itself ends every round in mutual cooperation. -/
theorem play_allC_self : play allC allC = fun _ => 0 :=
  play_eq_of_forall fun _ => outcome_eq_zero (allC_coop _ _) (allC_coop _ _)

/- **A path out of every Nash equilibrium.** If `S < P < R < T`, `P - S < δ (R - S)` and `δ < 1`,
then for every pure strategy `a` that is a Nash equilibrium, `offPathCooperator a` is a neutral
mutant of `a`, and some pure strategy is unable to invade `a` but can invade
`offPathCooperator a`: `exploiter k` when the play of `a` against itself reaches mutual
cooperation first in round `k`, and `allC` when it never does. -/
theorem exists_path_out {δ : ℝ} (hSP : S < P) (hPR : P < R) (hRT : R < T)
    (hδ : P - S < δ * (R - S)) (hδ₁ : δ < 1) {a : PureStrategy}
    (ha : ∀ b, payoff R S T P δ b a ≤ payoff R S T P δ a a) :
    ∃ a' a'' : PureStrategy, IsNeutralMutant (payoff R S T P δ) a a' ∧
      UnableToInvade (payoff R S T P δ) a a'' ∧ CanInvade (payoff R S T P δ) a' a'' := by
  have hδ₀ : 0 < δ := by
    by_contra! h
    nlinarith
  have h1δ : 0 < 1 - δ := by linarith
  let a' : PureStrategy := ⟨offPathCooperator a.1, isPure_ofAction _⟩
  have hagree := offPathCooperator_coop_play_self a.2
  have hneutral : IsNeutralMutant (payoff R S T P δ) a a' := isNeutralMutant_of_agree hagree δ
  have ha'a' : play a'.1 a'.1 = play a.1 a.1 := (play_of_agree hagree).2.2
  -- the positive constant `(1 - δ) (S - P) + δ (R - P) = (S - P) + δ (R - S)`
  have hpos : 0 < (1 - δ) * (S - P) + δ * (R - P) := by linarith
  refine ⟨a', ?_⟩
  by_cases hc : ∃ t, play a.1 a.1 t = 0
  · classical
    set k := Nat.find hc
    have hk : play a.1 a.1 k = 0 := Nat.find_spec hc
    have hlt : ∀ t < k, play a.1 a.1 t = 3 := fun t ht =>
      (play_self a.1 t).resolve_left (Nat.find_min hc ht)
    let e : PureStrategy := ⟨exploiter k, isPure_ofAction _⟩
    obtain ⟨he3, he1, heC⟩ := play_exploiter_right hk hlt
    refine ⟨e, hneutral, ?_, Or.inl ?_⟩
    · -- `exploiter k` is unable to invade `a`
      rcases (ha e).lt_or_eq with h | h
      · exact Or.inl h
      · refine Or.inr ⟨h, ?_⟩
        have hcmp := le_payoff_sub (R := R) (S := S) (T := T) (P := P) (a := S - P)
          (b := R - P) hδ₀.le hδ₁ (p := a) (q := e) (r := e) (s := e) (k := k)
          (fun t ht => by rw [he3 t ht, play_exploiter_self])
          (by rw [he1, play_exploiter_self, payoffX_apply_one, payoffX_apply_three])
          (fun t ht => by
            rw [play_exploiter_self, payoffX_apply_three]
            linarith [le_payoffX_of_coop (S := S) (P := P) hRT.le (heC t ht)])
        have := mul_pos (pow_pos hδ₀ k) hpos
        linarith
    · -- `exploiter k` can invade `offPathCooperator a`
      have hcmp := le_payoff_sub (R := R) (S := S) (T := T) (P := P) (a := T - R) (b := 0)
        hδ₀.le hδ₁ (p := e) (q := a') (r := a') (s := a') (k := k)
        (fun t ht => by
          rw [ha'a', play_exploiter_offPathCooperator hk hlt, hlt t ht]
          simp [ht])
        (by
          rw [ha'a', play_exploiter_offPathCooperator hk hlt, hk]
          simp [payoffX_apply_two, payoffX_apply_zero])
        (fun t ht => by
          rw [ha'a', play_exploiter_offPathCooperator hk hlt]
          simp only [show ¬ t < k by omega, show t ≠ k by omega, ite_false, payoffX_apply_zero]
          linarith [(payoffX_mem_of_self (S := S) (T := T) hPR.le (play_self a.1 t)).2])
      have := mul_pos (pow_pos hδ₀ k) (mul_pos h1δ (sub_pos.2 hRT))
      nlinarith
  · simp only [not_exists] at hc
    have h3 : ∀ t, play a.1 a.1 t = 3 := fun t => (play_self a.1 t).resolve_left (hc t)
    let c : PureStrategy := ⟨allC, isPure_ofAction _⟩
    obtain ⟨hc2, hcC⟩ := play_allC_right h3
    refine ⟨c, hneutral, ?_, Or.inl ?_⟩
    · -- `allC` is unable to invade `a`
      rcases (ha c).lt_or_eq with h | h
      · exact Or.inl h
      · refine Or.inr ⟨h, ?_⟩
        have hcmp := le_payoff_sub (R := R) (S := S) (T := T) (P := P) (a := T - R) (b := 0)
          hδ₀.le hδ₁ (p := a) (q := c) (r := c) (s := c) (k := 0)
          (fun t ht => absurd ht (Nat.not_lt_zero t))
          (by rw [hc2, play_allC_self, payoffX_apply_two, payoffX_apply_zero])
          (fun t _ => by
            rw [play_allC_self, payoffX_apply_zero]
            linarith [le_payoffX_of_coop (S := S) (P := P) hRT.le (hcC t)])
        have := mul_pos h1δ (sub_pos.2 hRT)
        simp only [pow_zero, one_mul, mul_zero, add_zero] at hcmp
        linarith
    · -- `allC` can invade `offPathCooperator a`
      have hcmp := le_payoff_sub (R := R) (S := S) (T := T) (P := P) (a := S - P) (b := R - P)
        hδ₀.le hδ₁ (p := c) (q := a') (r := a') (s := a') (k := 0)
        (fun t ht => absurd ht (Nat.not_lt_zero t))
        (by
          rw [ha'a', play_allC_offPathCooperator h3, h3]
          simp [payoffX_apply_one, payoffX_apply_three])
        (fun t ht => by
          rw [ha'a', play_allC_offPathCooperator h3, h3]
          simp [show t ≠ 0 by omega, payoffX_apply_zero, payoffX_apply_three])
      simp only [pow_zero, one_mul] at hcmp
      linarith

/-! ### Infinitely many neutrally stable strategies -/

/- Defect in rounds `0, …, k - 1` and cooperate from round `k` on, as long as in every earlier
round `i` the co-player cooperated exactly when `k ≤ i`; defect otherwise. -/
noncomputable def delayedGrim (k : ℕ) : Strategy :=
  ofAction fun t h => k ≤ t ∧ ∀ i : Fin t, (h i = 0 ∨ h i = 2 ↔ k ≤ (i : ℕ))

/- The outcome of round `t` of `delayedGrim k` against itself: mutual defection before round `k`
and mutual cooperation from round `k` on. -/
def grimOutcome (k t : ℕ) : Fin 4 :=
  if k ≤ t then 0 else 3

/- `delayedGrim k` against itself ends every round in mutual cooperation or mutual defection. -/
theorem grimOutcome_mem (k t : ℕ) : grimOutcome k t = 0 ∨ grimOutcome k t = 3 := by
  unfold grimOutcome
  split_ifs <;> simp

/- In round `t` of `delayedGrim k` against itself, the co-player cooperates exactly when
`k ≤ t`. -/
theorem grimOutcome_coop_iff (k t : ℕ) :
    (grimOutcome k t = 0 ∨ grimOutcome k t = 2) ↔ k ≤ t := by
  unfold grimOutcome
  split_ifs with h <;> simp [h]

/- The history of `delayedGrim k` against itself reads the same from both sides. -/
theorem swap_comp_grimOutcome (k t : ℕ) :
    Equiv.swap 1 2 ∘ (fun i : Fin t => grimOutcome k i) = fun i : Fin t => grimOutcome k i :=
  swap_comp_eq_self fun i => grimOutcome_mem k i

/- After the outcomes of `delayedGrim k` against itself, `delayedGrim k` cooperates exactly from
round `k` on. -/
theorem delayedGrim_coop_grimOutcome (k t : ℕ) :
    (delayedGrim k).coop t (fun i : Fin t => grimOutcome k i) = 1 ↔ k ≤ t := by
  rw [delayedGrim, ofAction_coop_eq_one_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, fun i => grimOutcome_coop_iff k i⟩⟩

/- Once the co-player's action in an earlier round `i` departs from cooperating exactly when
`k ≤ i`, `delayedGrim k` defects. -/
theorem delayedGrim_coop_ne_one {k t : ℕ} {h : Fin t → Fin 4} (i : Fin t)
    (hi : ¬ ((h i = 0 ∨ h i = 2) ↔ k ≤ (i : ℕ))) : (delayedGrim k).coop t h ≠ 1 := by
  rw [delayedGrim, Ne, ofAction_coop_eq_one_iff]
  exact fun ⟨_, h'⟩ => hi (h' i)

/- An outcome read from the co-player's side has the co-player cooperating exactly when the
outcome has player I cooperating; a copy of the private
`IteratedGameMeanDistribution.swap_or_iff'`. -/
private theorem swap_eq_zero_or_two_iff (o : Fin 4) :
    (Equiv.swap 1 2 o = 0 ∨ Equiv.swap 1 2 o = 2) ↔ (o = 0 ∨ o = 1) := by
  fin_cases o <;> decide

/- In the outcome of a round after a history, a strategy that cooperates exactly when `k ≤ t`
against `delayedGrim k` reproduces the outcome of `delayedGrim k` against itself. -/
private theorem outcome_grim {σ : Strategy} {k t : ℕ}
    (hσ : σ.coop t (fun i : Fin t => grimOutcome k i) = 1 ↔ k ≤ t) :
    outcome σ (delayedGrim k) t (fun i : Fin t => grimOutcome k i) = grimOutcome k t := by
  by_cases ht : k ≤ t
  · rw [show grimOutcome k t = 0 by simp [grimOutcome, ht]]
    exact outcome_eq_zero (hσ.2 ht)
      (by rw [swap_comp_grimOutcome]; exact (delayedGrim_coop_grimOutcome k t).2 ht)
  · rw [show grimOutcome k t = 3 by simp [grimOutcome, ht]]
    exact outcome_eq_three (mt hσ.1 ht)
      (by rw [swap_comp_grimOutcome]; exact mt (delayedGrim_coop_grimOutcome k t).1 ht)

/- `delayedGrim k` against itself defects before round `k` and cooperates from round `k` on. -/
theorem play_delayedGrim_self (k : ℕ) :
    play (delayedGrim k) (delayedGrim k) = grimOutcome k :=
  play_eq_of_forall fun t => outcome_grim (delayedGrim_coop_grimOutcome k t)

/- **Delayed grim strategies are neutrally stable.** If `S < P < R < T`, `T - R < δ (T - P)` and
`δ < 1`, then `delayedGrim k` is neutrally stable for every `k`: a pure strategy that departs from
its play against `delayedGrim k` earns strictly less than `delayedGrim k`, and one that does not
is a neutral mutant. -/
theorem isNeutrallyStable_delayedGrim {δ : ℝ} (hSP : S < P) (hPR : P < R) (hRT : R < T)
    (hδ : T - R < δ * (T - P)) (hδ₁ : δ < 1) (k : ℕ) :
    IsNeutrallyStable (payoff R S T P δ) ⟨delayedGrim k, isPure_ofAction _⟩ := by
  have hδ₀ : 0 < δ := by
    by_contra! h
    nlinarith
  have h1δ : 0 < 1 - δ := by linarith
  set g : PureStrategy := ⟨delayedGrim k, isPure_ofAction _⟩
  have hgg : play g.1 g.1 = grimOutcome k := play_delayedGrim_self k
  intro x
  -- `x` follows `delayedGrim k` in round `t` of their play when it cooperates exactly if `k ≤ t`
  let Follows : ℕ → Prop := fun t => ((play x.1 g.1 t = 0 ∨ play x.1 g.1 t = 1) ↔ k ≤ t)
  have hcoop : ∀ t, (fun i : Fin t => play x.1 g.1 i) = (fun i : Fin t => grimOutcome k i) →
      (Follows t ↔ (x.1.coop t (fun i : Fin t => grimOutcome k i) = 1 ↔ k ≤ t)) := by
    intro t hH
    simp only [Follows]
    rw [play_eq, hH, outcome_eq_zero_or_one_iff]
  have hfollow : ∀ t, (∀ i ≤ t, Follows i) → play x.1 g.1 t = grimOutcome k t := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro hf
      have hH : (fun i : Fin t => play x.1 g.1 i) = fun i : Fin t => grimOutcome k i := by
        funext i
        exact ih i i.isLt fun j hj => hf j (by omega)
      rw [play_eq, hH]
      exact outcome_grim ((hcoop t hH).1 (hf t le_rfl))
  by_cases hdev : ∃ t, ¬ Follows t
  · -- `x` departs first in round `t₀`, and earns strictly less than `delayedGrim k`
    classical
    refine Or.inl (Or.inl ?_)
    set t₀ := Nat.find hdev
    have ht₀ : ¬ Follows t₀ := Nat.find_spec hdev
    have hbefore : ∀ t < t₀, play x.1 g.1 t = grimOutcome k t := fun t ht =>
      hfollow t fun i hi => not_not.1 (Nat.find_min hdev (by omega))
    have hH₀ : (fun i : Fin t₀ => play x.1 g.1 i) = fun i : Fin t₀ => grimOutcome k i :=
      funext fun i => hbefore i i.isLt
    have hx₀ : ¬ (x.1.coop t₀ (fun i : Fin t₀ => grimOutcome k i) = 1 ↔ k ≤ t₀) :=
      fun h => ht₀ ((hcoop t₀ hH₀).2 h)
    -- after round `t₀`, `delayedGrim k` defects
    have hafter : ∀ t, t₀ < t → play x.1 g.1 t = 1 ∨ play x.1 g.1 t = 3 := by
      intro t ht
      rw [play_eq]
      refine outcome_eq_one_or_three (delayedGrim_coop_ne_one ⟨t₀, ht⟩ ?_)
      simp only [Function.comp_apply, swap_eq_zero_or_two_iff]
      exact ht₀
    have hlt : ∀ t < t₀, play x.1 g.1 t = play g.1 g.1 t := fun t ht => by
      rw [hbefore t ht, hgg]
    by_cases hk : k ≤ t₀
    · -- `x` defects in round `t₀` while `delayedGrim k` cooperates
      have h2 : play x.1 g.1 t₀ = 2 := by
        rw [play_eq, hH₀]
        exact outcome_eq_two (fun h => hx₀ ⟨fun _ => hk, fun _ => h⟩)
          (by rw [swap_comp_grimOutcome]; exact (delayedGrim_coop_grimOutcome k t₀).2 hk)
      have hcmp := payoff_sub_le (R := R) (S := S) (T := T) (P := P) (a := T - R) (b := P - R)
        hδ₀.le hδ₁ (p := x) (q := g) (r := g) (s := g) (k := t₀) hlt
        (by
          rw [h2, hgg, show grimOutcome k t₀ = 0 by simp [grimOutcome, hk], payoffX_apply_two,
            payoffX_apply_zero])
        (fun t ht => by
          rw [hgg, show grimOutcome k t = 0 by simp [grimOutcome, show k ≤ t by omega],
            payoffX_apply_zero]
          linarith [payoffX_le_of_defect (R := R) (T := T) hSP.le (hafter t ht)])
      have : 0 < δ ^ t₀ * (-((1 - δ) * (T - R) + δ * (P - R))) :=
        mul_pos (pow_pos hδ₀ t₀) (by linarith)
      linarith
    · -- `x` cooperates in round `t₀` while `delayedGrim k` defects
      have h1 : play x.1 g.1 t₀ = 1 := by
        rw [play_eq, hH₀]
        refine outcome_eq_one ?_
          (by rw [swap_comp_grimOutcome]; exact mt (delayedGrim_coop_grimOutcome k t₀).1 hk)
        by_contra h
        exact hx₀ ⟨fun h' => absurd h' h, fun h' => absurd h' hk⟩
      have hcmp := payoff_sub_le (R := R) (S := S) (T := T) (P := P) (a := S - P) (b := 0)
        hδ₀.le hδ₁ (p := x) (q := g) (r := g) (s := g) (k := t₀) hlt
        (by
          rw [h1, hgg, show grimOutcome k t₀ = 3 by simp [grimOutcome, hk], payoffX_apply_one,
            payoffX_apply_three])
        (fun t ht => by
          rw [hgg]
          linarith [payoffX_le_of_defect (R := R) (T := T) hSP.le (hafter t ht),
            (payoffX_mem_of_self (S := S) (T := T) hPR.le (grimOutcome_mem k t)).1])
      have : 0 < δ ^ t₀ * ((1 - δ) * (P - S)) :=
        mul_pos (pow_pos hδ₀ t₀) (mul_pos h1δ (by linarith))
      nlinarith
  · -- `x` never departs: it is a neutral mutant of `delayedGrim k`
    simp only [not_exists, not_not] at hdev
    have hxg : play x.1 g.1 = play g.1 g.1 := by
      rw [hgg]
      funext t
      exact hfollow t fun i _ => hdev i
    have hx : ∀ t, x.1.coop t (fun i : Fin t => grimOutcome k i) = 1 ↔ k ≤ t := fun t =>
      (hcoop t (by rw [hxg, hgg])).1 (hdev t)
    have hσ : ∀ t, x.1.coop t (fun i : Fin t => play g.1 g.1 i) =
        g.1.coop t (fun i : Fin t => play g.1 g.1 i) := fun t => by
      rw [hgg]
      exact (IsPure.coop_eq_coop_iff x.2 g.2).2
        ((hx t).trans (delayedGrim_coop_grimOutcome k t).symm)
    obtain ⟨-, h₂, h₃⟩ := play_of_agree hσ
    refine Or.inr ⟨payoff_eq_of_play_eq hxg δ, ?_⟩
    exact (payoff_eq_of_play_eq (c := x) (d := x) h₃ δ).trans
      (payoff_eq_of_play_eq (c := g) (d := x) h₂ δ).symm

/- **Levels of cooperation of delayed grim strategies.** For `0 ≤ δ < 1`, the discounted frequency
of mutual cooperation of `delayedGrim k` against itself is `δ ^ k`. -/
theorem discountedDist_delayedGrim_zero {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (k : ℕ) :
    discountedDist (delayedGrim k) (delayedGrim k) δ 0 = δ ^ k := by
  have hp : IsPure (delayedGrim k) := isPure_ofAction _
  have hf : ∀ t, δ ^ t * outcomeDist (delayedGrim k) (delayedGrim k) t 0 =
      if k ≤ t then δ ^ t else 0 := fun t => by
    rw [outcomeDist_of_isPure hp hp, play_delayedGrim_self]
    unfold grimOutcome
    split_ifs <;> simp_all
  have hs : Summable fun t => if k ≤ t then δ ^ t else (0 : ℝ) :=
    (summable_geometric_of_lt_one hδ₀ hδ₁).of_nonneg_of_le
      (fun t => by split_ifs <;> positivity) (fun t => by split_ifs; exacts [le_rfl, by positivity])
  rw [discountedDist_apply, tsum_congr hf, ← hs.sum_add_tsum_nat_add k,
    Finset.sum_eq_zero fun t ht => by simp [show ¬ k ≤ t by simpa using ht], zero_add]
  simp only [show ∀ t, k ≤ t + k from fun t => Nat.le_add_left k t, ite_true, pow_add]
  rw [tsum_mul_right, tsum_geometric_of_lt_one hδ₀ hδ₁]
  field_simp [show (1 - δ) ≠ 0 by linarith]

/-! ### Tit-for-tat, always-cooperate and always-defect -/

/- Tit-for-tat: cooperate in round `0`, then cooperate exactly when the co-player cooperated in the
previous round; the memory-one strategy `(1, 0, 1, 0; 1)`. -/
noncomputable def tft : Strategy :=
  memoryOne ![1, 0, 1, 0] 1

/- Always defect. -/
noncomputable def allD : Strategy :=
  ofAction fun _ _ => False

/- Defect in the even rounds and cooperate in the odd ones. -/
noncomputable def alternator : Strategy :=
  ofAction fun t _ => t % 2 = 1

/- Tit-for-tat cooperates in round `0`. -/
theorem tft_coop_zero (h : Fin 0 → Fin 4) : tft.coop 0 h = 1 :=
  rfl

/- After round `0`, tit-for-tat cooperates exactly when the previous round ended in `CC` or `DC`,
read from its own side. -/
theorem tft_coop_succ_eq_one_iff (t : ℕ) (h : Fin (t + 1) → Fin 4) :
    tft.coop (t + 1) h = 1 ↔ (h (Fin.last t) = 0 ∨ h (Fin.last t) = 2) := by
  simp only [tft, memoryOne_coop_succ]
  generalize h (Fin.last t) = o
  fin_cases o <;> simp

/- Tit-for-tat is pure. -/
theorem isPure_tft : IsPure tft := by
  intro t h
  cases t with
  | zero => exact Or.inr rfl
  | succ t =>
    simp only [tft, memoryOne_coop_succ]
    generalize h (Fin.last t) = o
    fin_cases o <;> simp

/- `allD` defects after every history. -/
theorem allD_coop_ne_one (t : ℕ) (h : Fin t → Fin 4) : allD.coop t h ≠ 1 := by
  rw [allD, Ne, ofAction_coop_eq_one_iff]
  exact id

/- Against tit-for-tat, tit-for-tat cooperates in round `t + 1` exactly when its co-player
cooperated in round `t`. -/
theorem tft_coop_play_succ_eq_one_iff (σ : Strategy) (t : ℕ) :
    tft.coop (t + 1) (Equiv.swap 1 2 ∘ fun i : Fin (t + 1) => play σ tft i) = 1 ↔
      (play σ tft t = 0 ∨ play σ tft t = 1) := by
  rw [tft_coop_succ_eq_one_iff]
  simp only [Function.comp_apply, Fin.val_last, swap_eq_zero_or_two_iff]

/- For `0 ≤ δ < 1`, the normalized discounted sum of a stream that is `a` in round `0` and `b`
afterwards. -/
private theorem discounted_first_then {δ a b : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    (1 - δ) * ∑' t : ℕ, δ ^ t * (if t = 0 then a else b) = (1 - δ) * a + δ * b := by
  have hs : Summable fun t : ℕ => δ ^ t * (if t = 0 then a else b) :=
    MathlibExt.DiscountedSum.summable_discounted (M := |a| + |b|) hδ₀ hδ₁ fun t => by
      split_ifs <;> linarith [abs_nonneg a, abs_nonneg b]
  have htail : ∀ t : ℕ, δ ^ (t + 1) * (if t + 1 = 0 then a else b) = δ ^ t * (δ * b) :=
    fun t => by
      rw [ite_eq_right (Nat.succ_ne_zero t), pow_succ]
      ring
  rw [hs.tsum_eq_zero_add, tsum_congr htail, tsum_mul_right, tsum_geometric_of_lt_one hδ₀ hδ₁]
  simp only [pow_zero, one_mul, ite_true]
  field_simp [show (1 - δ) ≠ 0 by linarith]

/- For `0 ≤ δ < 1`, the normalized discounted sum of a constant stream. -/
private theorem discounted_const {δ a : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    (1 - δ) * ∑' t : ℕ, δ ^ t * a = a := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one hδ₀ hδ₁]
  field_simp [show (1 - δ) ≠ 0 by linarith]

/- A pair whose play ends every round in the outcome `o` earns `payoffX R S T P o`. -/
theorem payoff_of_play_const {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) {a b : PureStrategy} {o : Fin 4}
    (h : play a.1 b.1 = fun _ => o) : payoff R S T P δ a b = payoffX R S T P o := by
  rw [payoff_eq hδ₀ hδ₁, h]
  exact discounted_const hδ₀ hδ₁

/- A history of mutual cooperation reads the same from both sides. -/
private theorem swap_comp_const_zero (n : ℕ) :
    (Equiv.swap (1 : Fin 4) 2 ∘ fun _ : Fin n => (0 : Fin 4)) = fun _ => 0 :=
  swap_comp_eq_self fun _ => Or.inl rfl

/- Tit-for-tat cooperates after a history of mutual cooperation. -/
theorem tft_coop_const_zero (t : ℕ) : tft.coop t (fun _ => 0) = 1 := by
  cases t with
  | zero => exact tft_coop_zero _
  | succ t => exact (tft_coop_succ_eq_one_iff _ _).2 (Or.inl rfl)

/- `allC` and tit-for-tat cooperate in every round, in either role and against themselves. -/
theorem play_allC_tft : play allC tft = fun _ => 0 :=
  play_eq_of_forall fun t => outcome_eq_zero (allC_coop _ _)
    (by rw [swap_comp_const_zero]; exact tft_coop_const_zero t)

theorem play_tft_allC : play tft allC = fun _ => 0 :=
  play_eq_of_forall fun t => outcome_eq_zero (tft_coop_const_zero t) (allC_coop _ _)

theorem play_tft_self : play tft tft = fun _ => 0 :=
  play_eq_of_forall fun t => outcome_eq_zero (tft_coop_const_zero t)
    (by rw [swap_comp_const_zero]; exact tft_coop_const_zero t)

/- `allD` exploits `allC` in every round. -/
theorem play_allD_allC : play allD allC = fun _ => 2 :=
  play_eq_of_forall fun _ => outcome_eq_two (allD_coop_ne_one _ _) (allC_coop _ _)

/- `allD` exploits tit-for-tat in round `0`; afterwards both defect. -/
theorem play_allD_tft : play allD tft = fun t => if t = 0 then 2 else 3 :=
  play_eq_of_forall fun t => by
    cases t with
    | zero => exact outcome_eq_two (allD_coop_ne_one _ _) (tft_coop_zero _)
    | succ t =>
      refine outcome_eq_three (allD_coop_ne_one _ _) ?_
      rw [Ne, tft_coop_succ_eq_one_iff]
      simp only [Function.comp_apply, Fin.val_last]
      split_ifs <;> decide

/- Against tit-for-tat, `alternator` exploits it in the even rounds and is exploited in the odd
ones. -/
theorem play_alternator_tft : play alternator tft = fun t => if t % 2 = 0 then 2 else 1 := by
  refine play_eq_of_forall fun t => ?_
  have halt : ∀ t (h : Fin t → Fin 4), alternator.coop t h = 1 ↔ t % 2 = 1 := fun t h => by
    rw [alternator, ofAction_coop_eq_one_iff]
  cases t with
  | zero => exact outcome_eq_two (by rw [Ne, halt]; decide) (tft_coop_zero _)
  | succ t =>
    have hlast : (Equiv.swap 1 2 ∘ fun i : Fin (t + 1) =>
        ((if (i : ℕ) % 2 = 0 then 2 else 1 : Fin 4))) (Fin.last t) =
        if t % 2 = 0 then 1 else 2 := by
      simp only [Function.comp_apply, Fin.val_last]
      split_ifs <;> decide
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht
    · have ht' : (t + 1) % 2 = 1 := by omega
      simp only [ht', show (1 : ℕ) ≠ 0 by omega, ite_false]
      refine outcome_eq_one ((halt _ _).2 ht') ?_
      rw [Ne, tft_coop_succ_eq_one_iff, hlast]
      simp [ht]
    · have ht' : (t + 1) % 2 = 0 := by omega
      simp only [ht', ite_true]
      refine outcome_eq_two (by rw [Ne, halt, ht']; decide) ?_
      rw [tft_coop_succ_eq_one_iff, hlast]
      simp [ht]

/- **Tit-for-tat resists every deviation.** If `T - R ≤ δ (T - P)`, `T - R ≤ δ (R - S)` and
`0 ≤ δ < 1`, no pure strategy earns more than `R` against tit-for-tat.
In round `t` let `w t` be `R` when tit-for-tat cooperates and `m = max ((1 - δ) S + δ R) P` when
it defects; then `(1 - δ) u_t ≤ w t - δ w (t + 1)` for the co-player's stage payoff `u_t`, and
these differences telescope to `w 0 = R`. -/
theorem payoff_le_of_tft {δ : ℝ} (h₁ : T - R ≤ δ * (T - P)) (h₂ : T - R ≤ δ * (R - S))
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (x : PureStrategy) :
    payoff R S T P δ x ⟨tft, isPure_tft⟩ ≤ R := by
  -- the value of a round in which tit-for-tat defects
  obtain ⟨m, hm₁, hm₂, hm₃⟩ : ∃ m : ℝ, (1 - δ) * S + δ * R ≤ m ∧ P ≤ m ∧
      (1 - δ) * T + δ * m ≤ R := by
    refine ⟨max ((1 - δ) * S + δ * R) P, le_max_left _ _, le_max_right _ _, ?_⟩
    rcases le_total ((1 - δ) * S + δ * R) P with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      nlinarith [mul_nonneg (sub_nonneg.2 hδ₁.le) (sub_nonneg.2 h₂)]
  -- whether tit-for-tat cooperates in round `t` of its play against `x`
  let c : ℕ → Prop := fun t => play x.1 tft t = 0 ∨ play x.1 tft t = 2
  let W : Prop → ℝ := fun p => by classical exact if p then R else m
  let w : ℕ → ℝ := fun t => W (c t)
  have hc0 : c 0 := by
    change play x.1 tft 0 = 0 ∨ play x.1 tft 0 = 2
    rw [play_eq, outcome_eq_zero_or_two_iff]
    exact tft_coop_zero _
  have hcs : ∀ t, c (t + 1) ↔ (play x.1 tft t = 0 ∨ play x.1 tft t = 1) := fun t => by
    change (play x.1 tft (t + 1) = 0 ∨ play x.1 tft (t + 1) = 2) ↔ _
    rw [play_eq x.1 tft (t + 1), outcome_eq_zero_or_two_iff, tft_coop_play_succ_eq_one_iff]
  have hstep : ∀ t, (1 - δ) * payoffX R S T P (play x.1 tft t) ≤ w t - δ * w (t + 1) := by
    intro t
    have hc1 := hcs t
    simp only [w, W]
    generalize ho : play x.1 tft t = o at hc1
    have hct : c t ↔ (o = 0 ∨ o = 2) := by simp only [c, ho]
    fin_cases o <;> simp_all [payoffX] <;> nlinarith
  have hbw : ∀ t, |w t| ≤ |R| + |m| := fun t => by
    simp only [w, W]
    split_ifs <;> linarith [abs_nonneg R, abs_nonneg m]
  have hsw := MathlibExt.DiscountedSum.summable_discounted hδ₀ hδ₁ hbw
  have hsu := MathlibExt.DiscountedSum.summable_discounted hδ₀ hδ₁
    (fun t => abs_payoffX_le (R := R) (S := S) (T := T) (P := P) (play x.1 tft t))
  have hsw' : Summable fun t => δ ^ (t + 1) * w (t + 1) := (summable_nat_add_iff 1).2 hsw
  have htel : ∑' t, δ ^ t * (w t - δ * w (t + 1)) = w 0 := by
    have : ∀ t, δ ^ t * (w t - δ * w (t + 1)) = δ ^ t * w t - δ ^ (t + 1) * w (t + 1) :=
      fun t => by ring
    rw [tsum_congr this, hsw.tsum_sub hsw', hsw.tsum_eq_zero_add]
    simp
  rw [payoff_eq hδ₀ hδ₁, ← tsum_mul_left]
  calc ∑' t, (1 - δ) * (δ ^ t * payoffX R S T P (play x.1 tft t))
      ≤ ∑' t, δ ^ t * (w t - δ * w (t + 1)) := by
        refine Summable.tsum_le_tsum (fun t => ?_) (hsu.mul_left _) ?_
        · calc (1 - δ) * (δ ^ t * payoffX R S T P (play x.1 tft t))
              = δ ^ t * ((1 - δ) * payoffX R S T P (play x.1 tft t)) := by ring
            _ ≤ δ ^ t * (w t - δ * w (t + 1)) :=
              mul_le_mul_of_nonneg_left (hstep t) (pow_nonneg hδ₀ t)
        · refine MathlibExt.DiscountedSum.summable_discounted
            (M := 2 * (|R| + |m|)) hδ₀ hδ₁ fun t => ?_
          calc |w t - δ * w (t + 1)| ≤ |w t| + |δ * w (t + 1)| := abs_sub _ _
            _ ≤ |w t| + |w (t + 1)| := by
                rw [abs_mul, abs_of_nonneg hδ₀]
                nlinarith [abs_nonneg (w (t + 1))]
            _ ≤ 2 * (|R| + |m|) := by linarith [hbw t, hbw (t + 1)]
    _ = R := by
        rw [htel]
        simp [w, W, hc0]

/- Against tit-for-tat, defecting in the even rounds and cooperating in the odd ones meets the
stream `T, S, T, S, …`, whose normalized discounted sum is `(T + δ S) / (1 + δ)`. -/
theorem payoff_alternator_tft {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    payoff R S T P δ ⟨alternator, isPure_ofAction _⟩ ⟨tft, isPure_tft⟩ =
      (T + δ * S) / (1 + δ) := by
  rw [payoff_eq hδ₀ hδ₁]
  change (1 - δ) * ∑' t, δ ^ t * payoffX R S T P (play alternator tft t) = _
  rw [play_alternator_tft]
  set f : ℕ → ℝ := fun t => δ ^ t * payoffX R S T P (if t % 2 = 0 then 2 else 1) with hf
  have hδ2 : δ ^ 2 < 1 := by nlinarith
  have heven : ∀ k : ℕ, f (2 * k) = (δ ^ 2) ^ k * T := fun k => by
    simp only [hf, Nat.mul_mod_right, ite_true, pow_mul]
    rfl
  have hodd : ∀ k : ℕ, f (2 * k + 1) = (δ ^ 2) ^ k * (δ * S) := fun k => by
    simp only [hf, show (2 * k + 1) % 2 = 1 by omega, one_ne_zero, ite_false, pow_succ, pow_mul]
    change (δ ^ 2) ^ k * δ * S = _
    ring
  have he : Summable fun k => f (2 * k) := by
    simp only [heven]
    exact (summable_geometric_of_lt_one (sq_nonneg δ) hδ2).mul_right T
  have ho : Summable fun k => f (2 * k + 1) := by
    simp only [hodd]
    exact (summable_geometric_of_lt_one (sq_nonneg δ) hδ2).mul_right _
  rw [← tsum_even_add_odd he ho]
  simp only [heven, hodd, tsum_mul_right, tsum_geometric_of_lt_one (sq_nonneg δ) hδ2]
  have h1 : (1 : ℝ) - δ ^ 2 ≠ 0 := by linarith
  have h2 : (1 : ℝ) + δ ≠ 0 := by linarith
  field_simp
  ring

/-- **Tit-for-tat, always-cooperate and always-defect in the repeated prisoner's dilemma.** Let
`S < P < R < T`. Tit-for-tat (`tft`, the memory-one strategy `(1, 0, 1, 0; 1)`) cooperates in round
`0` and then cooperates exactly when the co-player cooperated in the previous round;
always-cooperate (`allC`) cooperates and always-defect (`allD`) defects in every round.

1. For every real `δ`, always-cooperate is a neutral mutant of tit-for-tat, which is therefore
   not evolutionarily stable.
2. For `0 ≤ δ < 1`, always-defect can invade always-cooperate.
3. If `T - R < δ (T - P)` and `δ < 1`, always-defect is unable to invade tit-for-tat, and there is
   `0 < x₀ < 1` such that for every `0 ≤ x ≤ 1`, always-defect earns strictly more against the
   population playing tit-for-tat with probability `1 - x` and always-cooperate with probability
   `x` than tit-for-tat and than always-cooperate earn against it exactly when `x₀ < x`.
4. For `0 ≤ δ < 1`, both players playing tit-for-tat is a Nash equilibrium if and only if
   `T - R ≤ δ (T - P)` and `T - R ≤ δ (R - S)`.
5. If `T + S < 2 R`, there is `δ₀ < 1` such that for every `δ₀ ≤ δ < 1`, both players playing
   tit-for-tat is a Nash equilibrium.
6. If `2 R ≤ T + S`, then for no `0 ≤ δ < 1` is both players playing tit-for-tat a Nash
   equilibrium.

Source: J. García and M. van Veelen, Frontiers in Robotics and AI 5 (2018) 102, Section 2.2 (TFT
is a Nash equilibrium for a large enough continuation probability but not an ESS, ALLC is a
neutral mutant, and ALLD, which cannot invade TFT alone, invades a population of TFT and ALLC in
which ALLC is abundant enough) and Section 3.3 with Figure 3A (the same path, computed for
`δ = 3 / 4`). The bounds on `δ`, the threshold `x₀` and items 4 to 6 are derived here; the source
states no condition on `T + S`. -/
theorem tit_for_tat_indirect_invasion (hSP : S < P) (hPR : P < R) (hRT : R < T) :
    (∀ δ : ℝ, IsNeutralMutant (payoff R S T P δ) ⟨tft, isPure_tft⟩ ⟨allC, isPure_ofAction _⟩ ∧
      ¬ IsEvolutionarilyStable (payoff R S T P δ) ⟨tft, isPure_tft⟩) ∧
    (∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      CanInvade (payoff R S T P δ) ⟨allC, isPure_ofAction _⟩ ⟨allD, isPure_ofAction _⟩) ∧
    (∀ δ : ℝ, T - R < δ * (T - P) → δ < 1 →
      UnableToInvade (payoff R S T P δ) ⟨tft, isPure_tft⟩ ⟨allD, isPure_ofAction _⟩ ∧
      ∃ x₀ : ℝ, 0 < x₀ ∧ x₀ < 1 ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        ((1 - x) * payoff R S T P δ ⟨tft, isPure_tft⟩ ⟨tft, isPure_tft⟩ +
            x * payoff R S T P δ ⟨tft, isPure_tft⟩ ⟨allC, isPure_ofAction _⟩ <
          (1 - x) * payoff R S T P δ ⟨allD, isPure_ofAction _⟩ ⟨tft, isPure_tft⟩ +
            x * payoff R S T P δ ⟨allD, isPure_ofAction _⟩ ⟨allC, isPure_ofAction _⟩ ∧
         (1 - x) * payoff R S T P δ ⟨allC, isPure_ofAction _⟩ ⟨tft, isPure_tft⟩ +
            x * payoff R S T P δ ⟨allC, isPure_ofAction _⟩ ⟨allC, isPure_ofAction _⟩ <
          (1 - x) * payoff R S T P δ ⟨allD, isPure_ofAction _⟩ ⟨tft, isPure_tft⟩ +
            x * payoff R S T P δ ⟨allD, isPure_ofAction _⟩ ⟨allC, isPure_ofAction _⟩ ↔
          x₀ < x)) ∧
    (∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      ((symmetricGame (payoff R S T P δ)).IsNash (fun _ => ⟨tft, isPure_tft⟩) ↔
        T - R ≤ δ * (T - P) ∧ T - R ≤ δ * (R - S))) ∧
    (T + S < 2 * R → ∃ δ₀ : ℝ, δ₀ < 1 ∧ ∀ δ : ℝ, δ₀ ≤ δ → δ < 1 →
      (symmetricGame (payoff R S T P δ)).IsNash fun _ => ⟨tft, isPure_tft⟩) ∧
    (2 * R ≤ T + S → ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      ¬ (symmetricGame (payoff R S T P δ)).IsNash fun _ => ⟨tft, isPure_tft⟩) := by
  set y : PureStrategy := ⟨tft, isPure_tft⟩
  set c : PureStrategy := ⟨allC, isPure_ofAction _⟩
  set d : PureStrategy := ⟨allD, isPure_ofAction _⟩
  have hneutral : ∀ δ : ℝ, IsNeutralMutant (payoff R S T P δ) y c := fun δ =>
    isNeutralMutant_of_agree (fun t => by
      simp only [y, c, play_tft_self, allC_coop]
      cases t with
      | zero => exact (tft_coop_zero _).symm
      | succ t => exact ((tft_coop_succ_eq_one_iff _ _).2 (Or.inl rfl)).symm) δ
  have hyy : ∀ {δ : ℝ}, 0 ≤ δ → δ < 1 → payoff R S T P δ y y = R := fun h0 h1 =>
    (payoff_of_play_const (a := y) (b := y) h0 h1 play_tft_self).trans (payoffX_apply_zero R S T P)
  have hyc : ∀ {δ : ℝ}, 0 ≤ δ → δ < 1 → payoff R S T P δ y c = R := fun h0 h1 =>
    (payoff_of_play_const (a := y) (b := c) h0 h1 play_tft_allC).trans (payoffX_apply_zero R S T P)
  have hcy : ∀ {δ : ℝ}, 0 ≤ δ → δ < 1 → payoff R S T P δ c y = R := fun h0 h1 =>
    (payoff_of_play_const (a := c) (b := y) h0 h1 play_allC_tft).trans (payoffX_apply_zero R S T P)
  have hcc : ∀ {δ : ℝ}, 0 ≤ δ → δ < 1 → payoff R S T P δ c c = R := fun h0 h1 =>
    (payoff_of_play_const (a := c) (b := c) h0 h1 play_allC_self).trans (payoffX_apply_zero R S T P)
  have hdc : ∀ {δ : ℝ}, 0 ≤ δ → δ < 1 → payoff R S T P δ d c = T := fun h0 h1 =>
    (payoff_of_play_const (a := d) (b := c) h0 h1 play_allD_allC).trans (payoffX_apply_two R S T P)
  have hdy : ∀ {δ : ℝ}, 0 ≤ δ → δ < 1 → payoff R S T P δ d y = (1 - δ) * T + δ * P :=
    fun h0 h1 => by
      rw [payoff_eq h0 h1]
      simp only [d, y, play_allD_tft]
      rw [← discounted_first_then h0 h1]
      congr 2
      funext t
      split_ifs <;> rfl
  have hnash : ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      ((symmetricGame (payoff R S T P δ)).IsNash (fun _ => y) ↔
        T - R ≤ δ * (T - P) ∧ T - R ≤ δ * (R - S)) := fun δ h0 h1 => by
    rw [symmetricGame_isNash_iff, hyy h0 h1]
    refine ⟨fun hN => ⟨?_, ?_⟩, fun h x => payoff_le_of_tft h.1 h.2 h0 h1 x⟩
    · -- always-defect earns `(1 - δ) T + δ P` against tit-for-tat
      have hle := hN d
      rw [hdy h0 h1] at hle
      linarith
    · -- defecting in the even rounds and cooperating in the odd ones earns `(T + δ S) / (1 + δ)`
      have hle := hN ⟨alternator, isPure_ofAction _⟩
      rw [payoff_alternator_tft h0 h1, div_le_iff₀ (by linarith)] at hle
      linarith
  refine ⟨fun δ => ⟨hneutral δ, not_isEvolutionarilyStable_of_isNeutralMutant (hneutral δ) ?_⟩,
    fun δ h0 h1 => Or.inl (by rw [hcc h0 h1, hdc h0 h1]; exact hRT),
    fun δ hδ h1 => ?_, hnash, fun h => ?_, fun h δ h0 h1 hN => ?_⟩
  · intro heq
    have := congrArg (fun a : PureStrategy => a.1.coop 1 (fun _ => 1)) heq
    simp only [c, y] at this
    rw [allC_coop, eq_comm, tft_coop_succ_eq_one_iff] at this
    simp at this
  · have h0 : 0 < δ := by
      by_contra! h
      nlinarith
    refine ⟨Or.inl (by rw [hdy h0.le h1, hyy h0.le h1]; linarith), ?_⟩
    refine ⟨(R - (1 - δ) * T - δ * P) / (δ * (T - P)), by
      apply div_pos <;> nlinarith, by
      rw [div_lt_one (by nlinarith)]
      nlinarith, fun x hx0 hx1 => ?_⟩
    rw [hyy h0.le h1, hyc h0.le h1, hcy h0.le h1, hcc h0.le h1, hdy h0.le h1, hdc h0.le h1,
      and_self, div_lt_iff₀ (by nlinarith)]
    constructor <;> intro h <;> nlinarith
  · refine ⟨max ((T - R) / (T - P)) ((T - R) / (R - S)), ?_, fun δ hδ h1 => ?_⟩
    · rw [max_lt_iff, div_lt_one (by linarith), div_lt_one (by linarith)]
      constructor <;> linarith
    · have h0 : 0 ≤ δ := le_trans (le_max_of_le_left (div_nonneg (by linarith) (by linarith))) hδ
      refine (hnash δ h0 h1).2 ⟨?_, ?_⟩
      · rw [← div_le_iff₀ (by linarith)]
        exact le_trans (le_max_left _ _) hδ
      · rw [← div_le_iff₀ (by linarith)]
        exact le_trans (le_max_right _ _) hδ
  · have h₂ := ((hnash δ h0 h1).1 hN).2
    nlinarith

/-! ### The results -/

/-- **No ESS or RAII strategy, and many NSSs, in the repeated prisoner's dilemma.** Let the stage
payoffs satisfy `S < P < R < T`, and let the pure strategies (`IsPure`) form the symmetric game
with payoff `payoff R S T P δ`, to which `IsEvolutionarilyStable`,
`IsRobustAgainstIndirectInvasions`, `IsNeutrallyStable`, `IsNeutralMutant`, `UnableToInvade`,
`CanInvade` and the Nash equilibria of `symmetricGame (payoff R S T P δ)` refer.

1. For every real `δ` and every pure strategy `s`: if `s` is evolutionarily stable, it is robust
   against indirect invasions; if it is robust against indirect invasions, it is neutrally
   stable; and if it is neutrally stable, both players playing `s` is a Nash equilibrium.
2. For every real `δ`, no pure strategy is evolutionarily stable.
3. If `P - S < δ (R - S)` and `δ < 1`, then for every pure strategy `s` such that both players
   playing `s` is a Nash equilibrium, there are pure strategies `s'` and `s''` such that `s'` is a
   neutral mutant of `s`, `s''` is unable to invade `s`, and `s''` can invade `s'`; and no pure
   strategy is robust against indirect invasions.
4. If `T - R < δ (T - P)` and `δ < 1`, then the set of pure strategies `s` for which both players
   playing `s` is a Nash equilibrium and the set of neutrally stable pure strategies are infinite,
   and so are the sets of the levels of cooperation `discountedDist s s δ 0` (the discounted
   frequency of mutual cooperation when `s` plays itself) of the strategies in each set.

Source: J. García and M. van Veelen, Frontiers in Robotics and AI 5 (2018) 102. Item 1 is
Figure 1 of Section 2.2. Section 2.2 and the caption of Figure 1 state, for the repeated
prisoner's dilemma with sufficiently many repetitions, that no strategy is ESS (crediting Selten
and Hammerstein 1984) or RAII, that from any Nash equilibrium a path out can be built in which a
neutral mutant opens the door to a strategy that would not have been able to invade on its own
(crediting García and van Veelen 2016), and that there are infinitely many Nash equilibria and
NSSs (crediting Fudenberg and Maskin 1986 and Bendor and Swistak 1995), with cooperative as well
as uncooperative outcomes; Section 3.3 ("Cycles: no RAII, but plenty of NSS") repeats that
neutral mutants open the door to mutants with more or less cooperation. The proofs, the bounds on
`δ` and the measure of the level of cooperation are derived here. -/
theorem indirect_invasions_repeated_prisoners_dilemma (hSP : S < P) (hPR : P < R)
    (hRT : R < T) :
    (∀ (δ : ℝ) (s : PureStrategy),
      (IsEvolutionarilyStable (payoff R S T P δ) s →
        IsRobustAgainstIndirectInvasions (payoff R S T P δ) s) ∧
      (IsRobustAgainstIndirectInvasions (payoff R S T P δ) s →
        IsNeutrallyStable (payoff R S T P δ) s) ∧
      (IsNeutrallyStable (payoff R S T P δ) s →
        (symmetricGame (payoff R S T P δ)).IsNash fun _ => s)) ∧
    (∀ (δ : ℝ) (s : PureStrategy), ¬ IsEvolutionarilyStable (payoff R S T P δ) s) ∧
    (∀ δ : ℝ, P - S < δ * (R - S) → δ < 1 →
      (∀ s : PureStrategy, (symmetricGame (payoff R S T P δ)).IsNash (fun _ => s) →
        ∃ s' s'' : PureStrategy, IsNeutralMutant (payoff R S T P δ) s s' ∧
          UnableToInvade (payoff R S T P δ) s s'' ∧ CanInvade (payoff R S T P δ) s' s'') ∧
      ∀ s : PureStrategy, ¬ IsRobustAgainstIndirectInvasions (payoff R S T P δ) s) ∧
    (∀ δ : ℝ, T - R < δ * (T - P) → δ < 1 →
      {s : PureStrategy | (symmetricGame (payoff R S T P δ)).IsNash fun _ => s}.Infinite ∧
      {s : PureStrategy | IsNeutrallyStable (payoff R S T P δ) s}.Infinite ∧
      ((fun s : PureStrategy => discountedDist s.1 s.1 δ 0) ''
        {s | (symmetricGame (payoff R S T P δ)).IsNash fun _ => s}).Infinite ∧
      ((fun s : PureStrategy => discountedDist s.1 s.1 δ 0) ''
        {s | IsNeutrallyStable (payoff R S T P δ) s}).Infinite) := by
  refine ⟨fun δ s => ⟨IsEvolutionarilyStable.isRobustAgainstIndirectInvasions,
    IsRobustAgainstIndirectInvasions.isNeutrallyStable, IsNeutrallyStable.isNash⟩,
    fun δ s => not_isEvolutionarilyStable δ s, fun δ hδ hδ₁ => ?_, fun δ hδ hδ₁ => ?_⟩
  · have hpath : ∀ s : PureStrategy, (symmetricGame (payoff R S T P δ)).IsNash (fun _ => s) →
        ∃ s' s'' : PureStrategy, IsNeutralMutant (payoff R S T P δ) s s' ∧
          UnableToInvade (payoff R S T P δ) s s'' ∧ CanInvade (payoff R S T P δ) s' s'' :=
      fun s hs => exists_path_out hSP hPR hRT hδ hδ₁ ((symmetricGame_isNash_iff _ s).1 hs)
    refine ⟨hpath, fun s hs => ?_⟩
    obtain ⟨s', s'', hn, -, hc⟩ := hpath s hs.isNeutrallyStable.isNash
    exact not_isRobustAgainstIndirectInvasions_of_isNeutralMutant hn hc hs
  · have hδ₀ : 0 < δ := by
      by_contra! h
      nlinarith
    have hlevels : ((fun s : PureStrategy => discountedDist s.1 s.1 δ 0) ''
        {s | IsNeutrallyStable (payoff R S T P δ) s}).Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun k : ℕ => δ ^ k)
        (pow_right_injective₀ hδ₀ hδ₁.ne) fun k =>
          ⟨⟨delayedGrim k, isPure_ofAction _⟩, isNeutrallyStable_delayedGrim hSP hPR hRT hδ hδ₁ k,
            discountedDist_delayedGrim_zero hδ₀.le hδ₁ k⟩
    have hsub : {s : PureStrategy | IsNeutrallyStable (payoff R S T P δ) s} ⊆
        {s | (symmetricGame (payoff R S T P δ)).IsNash fun _ => s} :=
      fun s hs => IsNeutrallyStable.isNash hs
    have hlevels' := hlevels.mono (Set.image_mono hsub)
    exact ⟨hlevels'.of_image _, hlevels.of_image _, hlevels', hlevels⟩

end Domains.Biology.Ecology.IndirectInvasionsRepeatedPrisonersDilemma
