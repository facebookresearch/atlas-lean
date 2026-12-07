/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FriedmanFolkTheorem
import Mathlib.Tactic

/-! Tests for `MathlibExt.GameTheory.FriedmanFolkTheorem`.

* A prisoner's dilemma with a fair public coin that recommends mutual cooperation or a
  cooperate/defect profile. The target `(3/2, 4)` is a non-pure feasible payoff with unequal
  coordinates. Nash reversion is subgame perfect exactly when `4/5 ≤ δ`, and its expected
  normalized payoff is exactly the target for every `0 ≤ δ < 1`. At `δ = 3/4` the deviation gain
  averaged over the coin passes the incentive test, but the profile is not subgame perfect: the
  incentive must hold after each realized recommendation.
* A 2×2 game without a pure equilibrium, so punishment must replay the mixed equilibrium
  `(2/3, 1/3)` with payoffs `(2/3, 2/3)`. The convex-hull form gives the non-pure, unequal
  target `(1, 3/4)` from a three-point combination.
* A game with a costly punishment action in which a player's minmax value `-1` is below their
  Nash payoff `1`. Nash reversion supports the non-pure target `(7/2, 3/2)`, but not a target
  that gives player `0` the payoff `0`, strictly above minmax and below the Nash payoff.
* The endpoint `δ = 1`, outside the theorems' range `0 ≤ δ < 1`: every finite-horizon payoff,
  `value` and `valueAfter` is `0`, so every profile passes the subgame-perfection comparison.
  Nash reversion in the prisoner's dilemma then has value `0`, not its target `3/2`, and for the
  below-Nash target the incentive inequality would read `0 ≤ -1`.

Infinite-horizon values, subgame perfection and the incentive condition are stated for
`0 ≤ δ < 1`, as in the theorems they instantiate.
-/

namespace MathlibExtTest.GameTheory.FriedmanFolkTheorem

open MathlibExt.GameTheory MathlibExt.GameTheory.MixedNashExistence
  MathlibExt.GameTheory.PublicLotteryRepeatedGame MathlibExt.GameTheory.FriedmanFolkTheorem
  Convexity

/-- The coin that shows `true` with probability `p`. -/
noncomputable def coin (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : StdSimplex ℝ Bool :=
  StdSimplex.duple true false hp0 (sub_nonneg.mpr hp1) (by ring)

theorem coin_weights (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    (coin p hp0 hp1).weights b = if b then p else 1 - p := by
  cases b <;> simp [coin, StdSimplex.duple]

theorem sum_profile_bool (f : (∀ _ : Fin 2, Bool) → ℝ) :
    ∑ a, f a = f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  rw [← (piFinTwoEquiv fun _ => Bool).symm.sum_comp, Fintype.sum_prod_type]
  have he : ∀ x y : Bool, (piFinTwoEquiv fun _ => Bool).symm (x, y) = ![x, y] := by
    intro x y; ext j; fin_cases j <;> rfl
  simp only [Fintype.sum_bool, he]
  ring

section PrisonersDilemma

/-- The prisoner's dilemma `(T, R, P, S) = (5, 3, 1, 0)`; `true` is defection. -/
def pd : StrategicGame (Fin 2) (fun _ => Bool) where
  payoff := fun i σ =>
    match σ 0, σ 1 with
    | false, false => 3
    | false, true => if i = 0 then 0 else 5
    | true, false => if i = 0 then 5 else 0
    | true, true => 1
  strategy_nonempty := fun _ => inferInstance

/-- A fair public coin. -/
noncomputable def fairCoin : StdSimplex ℝ Bool := coin (1 / 2) (by norm_num) (by norm_num)

/-- Heads recommends mutual cooperation; tails recommends that player `0` cooperates while
player `1` defects. -/
def recommend : Bool → (∀ _ : Fin 2, Bool) := fun ω => if ω then ![false, false] else ![false, true]

/-- Mutual defection, as point masses. -/
noncomputable def defect : ∀ _ : Fin 2, StdSimplex ℝ Bool := fun _ => StdSimplex.single true

theorem pd_isNash_defect : pd.IsNash (fun _ => true) := by
  rw [StrategicGame.isNash_iff_update_le]
  intro i t
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  fin_cases i <;> cases t <;> simp [pd, h01, h10]

theorem pd_isMixedNash_defect : IsMixedNash pd.payoff defect :=
  isMixedNash_single_of_isNash pd _ pd_isNash_defect

theorem pd_nash_payoff (i : Fin 2) : expectedPayoff pd.payoff defect i = 1 := by
  change expectedPayoff pd.payoff (fun j => StdSimplex.single ((fun _ => true) j)) i = 1
  rw [expectedPayoff_single]
  fin_cases i <;> rfl

theorem pd_target_zero : targetPayoff pd fairCoin recommend 0 = 3 / 2 := by
  simp [targetPayoff, fairCoin, coin_weights, recommend, pd]
  norm_num

theorem pd_target_one : targetPayoff pd fairCoin recommend 1 = 4 := by
  simp [targetPayoff, fairCoin, coin_weights, recommend, pd]
  norm_num

theorem pd_target (i : Fin 2) : targetPayoff pd fairCoin recommend i = ![3 / 2, 4] i := by
  fin_cases i
  · exact pd_target_zero
  · exact pd_target_one

/-- The expected normalized payoff is exactly the unequal, non-pure target `(3/2, 4)`, for
every discount factor in `[0, 1)`. -/
theorem pd_value (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    value pd fairCoin δ (nashReversionProfile recommend defect) 0 [] = 3 / 2 ∧
      value pd fairCoin δ (nashReversionProfile recommend defect) 1 [] = 4 := by
  rw [value_nashReversionProfile_nil _ _ _ _ hδ0 hδ1, value_nashReversionProfile_nil _ _ _ _
    hδ0 hδ1, pd_target_zero, pd_target_one]
  exact ⟨rfl, rfl⟩

/-- **The exact threshold.** For `0 ≤ δ < 1`, Nash reversion with the fair coin is subgame
perfect exactly when `4/5 ≤ δ`. The binding constraint is player `0` after heads, where
defecting gains `5 - 3`. -/
theorem pd_isSubgamePerfect_iff (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsSubgamePerfect pd fairCoin δ (nashReversionProfile recommend defect) ↔ 4 / 5 ≤ δ := by
  rw [isSubgamePerfect_nashReversionProfile_iff _ _ _ _ pd_isMixedNash_defect hδ0 hδ1]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  constructor
  · intro h
    have := h 0 true true (by simp [recommend])
    rw [pd_target_zero, pd_nash_payoff] at this
    simp [recommend, pd] at this
    linarith
  · intro hδ i ω b hb
    rw [pd_nash_payoff, pd_target]
    fin_cases i <;> cases ω <;> cases b <;>
      simp_all [recommend, pd] <;>
      nlinarith

/-- **Punishment is absorbing.** Player `0` defected after heads (the earlier period, listed
last), and both players then cooperated. For `0 ≤ δ < 1`, every player's expected normalized
payoff is still the stage Nash payoff `1`. -/
theorem pd_value_after_deviation (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (i : Fin 2) :
    value pd fairCoin δ (nashReversionProfile recommend defect) i
      [(true, ![false, false]), (true, ![true, false])] = 1 := by
  have hc : ¬ IsCooperative recommend ([(true, ![false, false]), (true, ![true, false])] :
      History (fun _ : Fin 2 => Bool) Bool) := by
    simp [isCooperative_cons, recommend]
  rw [(value_nashReversionProfile _ _ _ _ hδ0 hδ1 i).1]
  simp only [promisedValue, hc, ↓reduceIte]
  exact pd_nash_payoff i

theorem pd_isSubgamePerfect_four_fifths :
    IsSubgamePerfect pd fairCoin (4 / 5) (nashReversionProfile recommend defect) :=
  (pd_isSubgamePerfect_iff (4 / 5) (by norm_num) (by norm_num)).mpr le_rfl

/-- Subgame perfection at `δ = 4/5` rules out every behavior-strategy deviation of player `0`
at every history and coin outcome, including histories after a deviation. -/
theorem pd_no_profitable_deviation (τ : History (fun _ : Fin 2 => Bool) Bool → Bool →
      StdSimplex ℝ Bool) (h : History (fun _ : Fin 2 => Bool) Bool) (ω : Bool) :
    valueAfter pd fairCoin (4 / 5) (Function.update (nashReversionProfile recommend defect) 0 τ)
        0 h ω ≤
      valueAfter pd fairCoin (4 / 5) (nashReversionProfile recommend defect) 0 h ω :=
  pd_isSubgamePerfect_four_fifths 0 τ h ω

/-- **Averaging over the lottery is not enough.** At `δ = 3/4`, player `0`'s largest
deviation gain averaged over the coin, `(1/2) * 2 + (1/2) * 1`, passes the incentive test,
but Nash reversion is not subgame perfect: after heads, defecting pays. -/
theorem pd_average_test_passes_but_not_isSubgamePerfect :
    (1 - 3 / 4 : ℝ) * (fairCoin.weights true * (5 - 3) + fairCoin.weights false * (1 - 0)) ≤
        3 / 4 * (targetPayoff pd fairCoin recommend 0 - expectedPayoff pd.payoff defect 0) ∧
      ¬ IsSubgamePerfect pd fairCoin (3 / 4) (nashReversionProfile recommend defect) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [pd_target_zero, pd_nash_payoff]
    simp [fairCoin, coin_weights]
    norm_num
  · have := (pd_isSubgamePerfect_iff (3 / 4) (by norm_num) (by norm_num)).mp h
    norm_num at this

end PrisonersDilemma

section MixedPunishment

/-- A 2×2 game without a pure equilibrium (`true` is the first action of each player). -/
def cyclic : StrategicGame (Fin 2) (fun _ => Bool) where
  payoff := fun i σ =>
    if i = 0 then
      match σ 0, σ 1 with
      | true, true => 2
      | true, false => 0
      | false, true => 0
      | false, false => 1
    else
      match σ 0, σ 1 with
      | true, true => 0
      | true, false => 1
      | false, true => 2
      | false, false => 0
  strategy_nonempty := fun _ => inferInstance

/-- The unique equilibrium: player `0` plays `true` with probability `2/3`, player `1` with
probability `1/3`. -/
noncomputable def cyclicNash : ∀ _ : Fin 2, StdSimplex ℝ Bool :=
  ![coin (2 / 3) (by norm_num) (by norm_num), coin (1 / 3) (by norm_num) (by norm_num)]

theorem cyclic_not_isNash (σ : ∀ _ : Fin 2, Bool) : ¬ cyclic.IsNash σ := by
  rw [StrategicGame.isNash_iff_update_le]
  intro h
  have h0 := h 0 (!σ 0)
  have h1 := h 1 (!σ 1)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rcases hσ0 : σ 0 <;> rcases hσ1 : σ 1 <;>
    simp_all [cyclic, Function.update_apply] <;> linarith

theorem cyclic_nash_payoff (i : Fin 2) : expectedPayoff cyclic.payoff cyclicNash i = 2 / 3 := by
  rw [expectedPayoff, sum_profile_bool]
  fin_cases i <;> simp [Fin.prod_univ_two, cyclicNash, coin_weights, cyclic] <;> norm_num

theorem cyclic_isMixedNash : IsMixedNash cyclic.payoff cyclicNash := by
  intro i τ
  have ht := τ.total_of_fintype
  rw [Fintype.sum_bool] at ht
  rw [cyclic_nash_payoff, expectedPayoff, sum_profile_bool]
  fin_cases i <;>
    simp [Fin.prod_univ_two, cyclicNash, coin_weights, cyclic, Function.update_apply] <;>
    linarith

/-- `(1, 3/4) = (1/2) (2, 0) + (1/4) (0, 2) + (1/4) (0, 1)` is a feasible payoff. -/
theorem cyclic_target_mem :
    (![1, 3 / 4] : Fin 2 → ℝ) ∈
      convexHull ℝ (Set.range fun a : (∀ _ : Fin 2, Bool) => fun i => cyclic.payoff i a) := by
  have hmem : ∀ a : ∀ _ : Fin 2, Bool, (fun i => cyclic.payoff i a) ∈
      convexHull ℝ (Set.range fun a : (∀ _ : Fin 2, Bool) => fun i => cyclic.payoff i a) :=
    fun a => subset_convexHull ℝ _ ⟨a, rfl⟩
  have hc := convex_convexHull ℝ
    (Set.range fun a : (∀ _ : Fin 2, Bool) => fun i => cyclic.payoff i a)
  have hinner := hc (hmem ![false, true]) (hmem ![true, false]) (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have houter := hc (hmem ![true, true]) hinner (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  convert houter using 1
  ext i
  fin_cases i <;> norm_num [cyclic]

/-- **Mixed Nash reversion.** With the mixed equilibrium as the punishment, the target
`(1, 3/4)` is the exact expected normalized payoff of a subgame perfect equilibrium for all
sufficiently patient `δ < 1`. -/
theorem cyclic_folk :
    ∃ L : StdSimplex ℝ (∀ _ : Fin 2, Bool), (∀ i, targetPayoff cyclic L id i = ![1, 3 / 4] i) ∧
      ∃ δ₀ : ℝ, 0 ≤ δ₀ ∧ δ₀ < 1 ∧ ∀ δ, δ₀ < δ → δ < 1 →
        IsSubgamePerfect cyclic L δ (nashReversionProfile id cyclicNash) ∧
          ∀ i, value cyclic L δ (nashReversionProfile id cyclicNash) i [] = ![1, 3 / 4] i :=
  friedman_folk_theorem_convexHull cyclic cyclicNash cyclic_isMixedNash _ cyclic_target_mem
    fun i => by fin_cases i <;> norm_num [cyclic_nash_payoff]

end MixedPunishment

section Minmax

/-- Payoff of a player who plays the first argument against the second: `0` cooperates, `1`
defects and `2` punishes at a cost to the punisher. -/
def punishTable : Fin 3 → Fin 3 → ℝ :=
  ![![3, 0, -2], ![4, 1, -1], ![-5, -5, -5]]

/-- A symmetric game with a costly punishment action. -/
def punish : StrategicGame (Fin 2) (fun _ => Fin 3) where
  payoff := fun i σ => if i = 0 then punishTable (σ 0) (σ 1) else punishTable (σ 1) (σ 0)
  strategy_nonempty := fun _ => inferInstance

theorem punish_isNash_defect : punish.IsNash (fun _ => 1) := by
  rw [StrategicGame.isNash_iff_update_le]
  intro i t
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  fin_cases i <;> fin_cases t <;> simp [punish, punishTable, h01, h10] <;> norm_num

noncomputable def punishNash : ∀ _ : Fin 2, StdSimplex ℝ (Fin 3) := fun _ => StdSimplex.single 1

theorem punish_nash_payoff (i : Fin 2) : expectedPayoff punish.payoff punishNash i = 1 := by
  change expectedPayoff punish.payoff (fun j => StdSimplex.single ((fun _ => 1) j)) i = 1
  rw [expectedPayoff_single]
  fin_cases i <;> simp [punish, punishTable]

/-- **Minmax below the Nash payoff.** By punishing, player `1` holds player `0` to at most `-1`
whatever player `0` does, strictly below player `0`'s Nash payoff `1`. -/
theorem punish_minmax_lt_nash :
    (∀ b : Fin 3, punish.payoff 0 ![b, 2] ≤ -1) ∧
      -1 < expectedPayoff punish.payoff punishNash 0 := by
  refine ⟨fun b => ?_, by rw [punish_nash_payoff]; norm_num⟩
  fin_cases b <;> simp [punish, punishTable]

/-- Heads recommends mutual cooperation, tails recommends that player `0` defects against a
cooperating player `1`. -/
def punishRecommend : Bool → (∀ _ : Fin 2, Fin 3) := fun ω => if ω then ![0, 0] else ![1, 0]

theorem punish_target (i : Fin 2) :
    targetPayoff punish fairCoin punishRecommend i = ![7 / 2, 3 / 2] i := by
  fin_cases i <;>
    simp [targetPayoff, fairCoin, coin_weights, punishRecommend, punish,
      punishTable] <;> norm_num

/-- Nash reversion supports the target `(7/2, 3/2)` with exact expected normalized payoff. -/
theorem punish_folk :
    ∃ δ₀ : ℝ, 0 ≤ δ₀ ∧ δ₀ < 1 ∧ ∀ δ, δ₀ < δ → δ < 1 →
      IsSubgamePerfect punish fairCoin δ (nashReversionProfile punishRecommend punishNash) ∧
        ∀ i, value punish fairCoin δ (nashReversionProfile punishRecommend punishNash) i [] =
          ![7 / 2, 3 / 2] i := by
  obtain ⟨δ₀, h0, h1, h⟩ := friedman_folk_theorem punish fairCoin punishRecommend punishNash
    (isMixedNash_single_of_isNash punish _ punish_isNash_defect) fun i => by
      rw [punish_nash_payoff, punish_target]; fin_cases i <;> simp <;> norm_num
  exact ⟨δ₀, h0, h1, fun δ hδ hδ1 => ⟨(h δ hδ hδ1).1, fun i => by
    rw [(h δ hδ hδ1).2 i, punish_target]⟩⟩

/-- Both coin outcomes recommend that player `0` cooperates while player `1` defects. -/
def suckerRecommend : Bool → (∀ _ : Fin 2, Fin 3) := fun _ => ![0, 1]

/-- **Strictly individually rational but below the Nash payoff.** The target of
`suckerRecommend` gives player `0` the payoff `0`: strictly above the minmax value `-1`, but
below the Nash payoff `1`. Nash reversion does not support it for any `0 ≤ δ < 1`: defecting
gains `1` today and reversion raises player `0`'s continuation payoff. -/
theorem sucker_target_not_supported (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    targetPayoff punish fairCoin suckerRecommend 0 = 0 ∧
      -1 < targetPayoff punish fairCoin suckerRecommend 0 ∧
      targetPayoff punish fairCoin suckerRecommend 0 < expectedPayoff punish.payoff punishNash 0 ∧
      ¬ IsSubgamePerfect punish fairCoin δ (nashReversionProfile suckerRecommend punishNash) := by
  have ht : targetPayoff punish fairCoin suckerRecommend 0 = 0 := by
    simp [targetPayoff, suckerRecommend, punish, punishTable]
  refine ⟨ht, by rw [ht]; norm_num, by rw [ht, punish_nash_payoff]; norm_num, fun h => ?_⟩
  have := incentive_of_isSubgamePerfect punish fairCoin suckerRecommend punishNash hδ0 hδ1 h 0
    true 1 (by simp [suckerRecommend])
  rw [ht, punish_nash_payoff] at this
  simp [suckerRecommend, punish, punishTable] at this
  linarith

end Minmax

section EndpointOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  {Ω : Type*} [Fintype Ω]

/-- At `δ = 1` every finite-horizon expected normalized payoff is `0`: the factor `1 - δ`
vanishes. -/
private theorem horizonValue_at_one (G : StrategicGame ι A) (L : StdSimplex ℝ Ω)
    (ρ : Profile A Ω) (i : ι) (T : ℕ) (h : History A Ω) : horizonValue G L 1 ρ i T h = 0 := by
  induction T generalizing h with
  | zero => rfl
  | succ T ih =>
    simp only [horizonValue_succ, horizonValueAfter, ih]
    simp

private theorem value_at_one (G : StrategicGame ι A) (L : StdSimplex ℝ Ω) (ρ : Profile A Ω)
    (i : ι) (h : History A Ω) : value G L 1 ρ i h = 0 := by
  unfold value
  simp only [horizonValue_at_one]
  exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨0, tendsto_const_nhds⟩) tendsto_const_nhds

private theorem valueAfter_at_one (G : StrategicGame ι A) (L : StdSimplex ℝ Ω)
    (ρ : Profile A Ω) (i : ι) (h : History A Ω) (ω : Ω) : valueAfter G L 1 ρ i h ω = 0 := by
  have hA : ∀ T, horizonValueAfter G L 1 ρ i T h ω = 0 := by
    intro T
    simp only [horizonValueAfter, horizonValue_at_one]
    simp
  unfold valueAfter
  simp only [hA]
  exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨0, tendsto_const_nhds⟩) tendsto_const_nhds

/-- At `δ = 1` every profile passes the subgame-perfection comparison, since all `valueAfter`s
are `0`. -/
private theorem isSubgamePerfect_at_one (G : StrategicGame ι A) (L : StdSimplex ℝ Ω)
    (ρ : Profile A Ω) : IsSubgamePerfect G L 1 ρ := fun i τ h ω => by
  rw [valueAfter_at_one, valueAfter_at_one]

/-- **The endpoint `δ = 1` is excluded for a reason.** At `δ = 1`, Nash reversion in the
fair-coin prisoner's dilemma passes the subgame-perfection comparison but has value `0`, not its
target `3/2`; and Nash reversion to the below-Nash target `suckerRecommend` also passes it, while
the incentive inequality for the sucker recommendation would read `0 ≤ -1`. So the conclusions of
`value_nashReversionProfile_nil` and `incentive_of_isSubgamePerfect` fail at `δ = 1`. -/
theorem endpoint_one :
    IsSubgamePerfect pd fairCoin 1 (nashReversionProfile recommend defect) ∧
      value pd fairCoin 1 (nashReversionProfile recommend defect) 0 [] = 0 ∧
      value pd fairCoin 1 (nashReversionProfile recommend defect) 0 [] ≠
        targetPayoff pd fairCoin recommend 0 ∧
      IsSubgamePerfect punish fairCoin 1 (nashReversionProfile suckerRecommend punishNash) ∧
      (1 - 1) * (punish.payoff 0 (Function.update (suckerRecommend true) 0 1) -
          punish.payoff 0 (suckerRecommend true)) = 0 ∧
      1 * (targetPayoff punish fairCoin suckerRecommend 0 -
          expectedPayoff punish.payoff punishNash 0) = -1 ∧
      ¬ (1 - 1) * (punish.payoff 0 (Function.update (suckerRecommend true) 0 1) -
          punish.payoff 0 (suckerRecommend true)) ≤
        1 * (targetPayoff punish fairCoin suckerRecommend 0 -
          expectedPayoff punish.payoff punishNash 0) := by
  have ht : targetPayoff punish fairCoin suckerRecommend 0 = 0 := by
    simp [targetPayoff, suckerRecommend, punish, punishTable]
  have hr : 1 * (targetPayoff punish fairCoin suckerRecommend 0 -
      expectedPayoff punish.payoff punishNash 0) = -1 := by
    rw [ht, punish_nash_payoff]; norm_num
  have hl : (1 - 1 : ℝ) * (punish.payoff 0 (Function.update (suckerRecommend true) 0 1) -
      punish.payoff 0 (suckerRecommend true)) = 0 := by ring
  refine ⟨isSubgamePerfect_at_one _ _ _, value_at_one _ _ _ _ _, ?_,
    isSubgamePerfect_at_one _ _ _, hl, hr, ?_⟩
  · rw [value_at_one, pd_target_zero]; norm_num
  · rw [hl, hr]; norm_num

end EndpointOne

end MathlibExtTest.GameTheory.FriedmanFolkTheorem
