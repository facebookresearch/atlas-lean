/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PublicLotteryOneShot
public import MathlibExt.GameTheory.MixedUnilateralDeviation
public import Mathlib.Analysis.Convex.Combination

/-!
# Friedman's Nash-reversion folk theorem with a public lottery

Let `G` be a finite stage game with a mixed Nash equilibrium `α` and equilibrium payoffs
`e i = expectedPayoff G.payoff α i`. Each period a public lottery with law `L` draws an outcome
`ω`, and the recommendation map `r` turns it into a pure action profile `r ω`. The target payoff
of player `i` is `x i = ∑ ω, L ω * G.payoff i (r ω)`.

`nashReversionProfile r α` plays as follows. While every past realized action profile equals the
recommendation of its period (`IsCooperative`), every player plays the current recommendation
`r ω`. After any other history, every player draws from `α i`, privately and independently of
the other players and of the past, in every later period.

## Main results

* `value_nashReversionProfile_nil`: for every `0 ≤ δ < 1` the expected normalized payoff of the
  profile from the empty history is exactly `x i`.
* `nashReversionProfile_isSubgamePerfect`: for `0 ≤ δ < 1` and a mixed stage equilibrium `α`,
  if after every lottery outcome `ω` and for every action `b ≠ r ω i` of every player `i` the
  one-period gain from deviating is at most the discounted loss of reversion,
  `(1 - δ) * (u i (update (r ω) i b) - u i (r ω)) ≤ δ * (x i - e i)`, the profile is subgame
  perfect against arbitrary behavior-strategy deviations at every history.
* `incentive_of_isSubgamePerfect`: for `0 ≤ δ < 1`, this realization-by-realization condition
  is necessary for subgame perfection, without assuming that `α` is an equilibrium.
* `isSubgamePerfect_nashReversionProfile_iff`: for `0 ≤ δ < 1` and a mixed stage equilibrium
  `α`, subgame perfection holds exactly when the condition does, so averaging the incentive over
  the lottery is not enough.
* `friedman_folk_theorem`: if `e i < x i` for every player, there is `δ₀ ∈ [0, 1)` such that
  for every `δ₀ < δ < 1` the profile is subgame perfect with expected normalized payoff `x`.
* `friedman_folk_theorem_convexHull`: every vector of the convex hull of the pure stage payoff
  vectors that strictly exceeds `e` in every coordinate is the expected normalized payoff of a
  subgame perfect equilibrium for all sufficiently patient `δ < 1`, when the public lottery
  draws the recommended pure profile with the convex weights.

No full-dimensionality assumption is needed: punishments only replay the stage equilibrium.
The equilibrium `α` may be pure or mixed; `IsMixedNash` does not require full support.

In the convex-hull form the law of the public lottery is chosen together with the target: the
lottery draws each pure profile with its weight in a convex representation of `x`. The general
form takes any finite public lottery `L` and recommendation map `r` and supports exactly the
targets `∑ ω, L ω * u (r ω)`.

The statement proved here is the subgame-perfect, public-randomization version of Nash
reversion, as stated in Gibbons' textbook and in Fudenberg and Maskin's Theorem C. Friedman's
original 1971 result is stated for equilibria of the supergame in his sense; Nash reversion
after every history, including off-path ones, is what makes the profile subgame perfect here.

## References

* R. Gibbons, *Game Theory for Applied Economists*, Princeton University Press, 1992, §2.3.B,
  Theorem (Friedman 1971), p. 97, and Appendix 2.3.B, pp. 100–102.
* D. Fudenberg and E. Maskin, "The Folk Theorem in Repeated Games with Discounting or with
  Incomplete Information", Econometrica 54(3) (1986), 533–554, §2, Theorem C, p. 538, proof
  p. 539 (perfect equilibria with public randomization supporting payoffs above a stage Nash
  equilibrium).
* J. W. Friedman, "A Non-cooperative Equilibrium for Supergames", Review of Economic Studies 38
  (1971), 1–12.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FriedmanFolkTheorem

open Convexity Finset MathlibExt.GameTheory.MixedNashExistence
  MathlibExt.GameTheory.PublicLotteryRepeatedGame

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  {Ω : Type*} [Fintype Ω]

/-- A public history is cooperative when every realized action profile in it equals the
recommendation drawn by the lottery in its period. -/
def IsCooperative (r : Ω → ∀ i, A i) (h : History A Ω) : Prop :=
  ∀ p ∈ h, p.2 = r p.1

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [Fintype Ω] in
theorem isCooperative_nil (r : Ω → ∀ i, A i) : IsCooperative r ([] : History A Ω) := by
  simp [IsCooperative]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [Fintype Ω] in
theorem isCooperative_cons (r : Ω → ∀ i, A i) (ω : Ω) (a : ∀ i, A i) (h : History A Ω) :
    IsCooperative r ((ω, a) :: h) ↔ a = r ω ∧ IsCooperative r h := by
  simp [IsCooperative]

/-- Player `i`'s target payoff: the expected stage payoff of the recommended profile. -/
def targetPayoff (G : StrategicGame ι A) (L : StdSimplex ℝ Ω) (r : Ω → ∀ i, A i) (i : ι) : ℝ :=
  ∑ ω, L.weights ω * G.payoff i (r ω)

open Classical in
/-- Nash reversion with a public lottery: play the recommendation `r ω` after cooperative
histories, and the mixed stage equilibrium `α` after every other history. -/
noncomputable def nashReversionProfile (r : Ω → ∀ i, A i) (α : ∀ i, StdSimplex ℝ (A i)) :
    Profile A Ω :=
  fun i h ω => if IsCooperative r h then StdSimplex.single (r ω i) else α i

open Classical in
/-- Promised values before the lottery: the target payoff after cooperative histories and the
stage equilibrium payoff after the others. -/
noncomputable def promisedValue (G : StrategicGame ι A) (L : StdSimplex ℝ Ω) (r : Ω → ∀ i, A i)
    (α : ∀ i, StdSimplex ℝ (A i)) (i : ι) (h : History A Ω) : ℝ :=
  if IsCooperative r h then targetPayoff G L r i else expectedPayoff G.payoff α i

open Classical in
/-- Promised values after the lottery outcome `ω`: the normalized payoff of the recommendation
today followed by the target payoff, or the stage equilibrium payoff in the punishment phase. -/
noncomputable def promisedValueAfter (G : StrategicGame ι A) (L : StdSimplex ℝ Ω) (δ : ℝ)
    (r : Ω → ∀ i, A i) (α : ∀ i, StdSimplex ℝ (A i)) (i : ι) (h : History A Ω) (ω : Ω) : ℝ :=
  if IsCooperative r h then (1 - δ) * G.payoff i (r ω) + δ * targetPayoff G L r i
  else expectedPayoff G.payoff α i

section Values

variable (G : StrategicGame ι A) (L : StdSimplex ℝ Ω) (r : Ω → ∀ i, A i)
  (α : ∀ i, StdSimplex ℝ (A i))

theorem sum_promisedValueAfter (δ : ℝ) (i : ι) (h : History A Ω) :
    ∑ ω, L.weights ω * promisedValueAfter G L δ r α i h ω = promisedValue G L r α i h := by
  by_cases hc : IsCooperative r h
  · simp only [promisedValueAfter, promisedValue, hc, ↓reduceIte, mul_add, Finset.sum_add_distrib,
      sum_mul_const L.total_of_fintype, targetPayoff]
    simp only [mul_left_comm _ (1 - δ), ← Finset.mul_sum]
    ring
  · simp only [promisedValueAfter, promisedValue, hc, ↓reduceIte, sum_mul_const L.total_of_fintype]

theorem abs_promisedValue_le (i : ι) (h : History A Ω) :
    |promisedValue G L r α i h| ≤ |targetPayoff G L r i| + |expectedPayoff G.payoff α i| := by
  unfold promisedValue
  split_ifs
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (abs_nonneg _)

/-- In the cooperative phase, a player who mixes with `τ h ω` while the others follow the
recommendation reaches `Function.update (r ω) i b` with probability `(τ h ω) b`. -/
theorem oneShotValue_update_of_isCooperative (δ : ℝ) (i : ι)
    (τ : History A Ω → Ω → StdSimplex ℝ (A i)) {h : History A Ω} (hc : IsCooperative r h)
    (ω : Ω) :
    oneShotValue G δ (Function.update (nashReversionProfile r α) i τ) i
        (promisedValue G L r α i) h ω =
      ∑ b, (τ h ω).weights b * ((1 - δ) * G.payoff i (Function.update (r ω) i b) +
        δ * promisedValue G L r α i ((ω, Function.update (r ω) i b) :: h)) := by
  unfold oneShotValue actionProb
  rw [sum_prod_weights_eq_sum_update
    (fun j => Function.update (nashReversionProfile r α) i τ j h ω) (r ω) i ?_]
  · simp only [Function.update_self]
  · intro j hj
    simp only [Function.update_of_ne hj, nashReversionProfile, hc, ↓reduceIte]

/-- In the punishment phase, every player other than `i` draws from `α`, and the history stays
in the punishment phase. -/
theorem oneShotValue_update_of_not_isCooperative (δ : ℝ) (i : ι)
    (τ : History A Ω → Ω → StdSimplex ℝ (A i)) {h : History A Ω} (hc : ¬ IsCooperative r h)
    (ω : Ω) :
    oneShotValue G δ (Function.update (nashReversionProfile r α) i τ) i
        (promisedValue G L r α i) h ω =
      (1 - δ) * expectedPayoff G.payoff (Function.update α i (τ h ω)) i +
        δ * expectedPayoff G.payoff α i := by
  have hprof : ∀ j, Function.update (nashReversionProfile r α) i τ j h ω =
      Function.update α i (τ h ω) j := by
    intro j
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
    · simp only [Function.update_of_ne hj, nashReversionProfile, hc, ↓reduceIte]
  have hnext : ∀ a, promisedValue G L r α i ((ω, a) :: h) = expectedPayoff G.payoff α i := by
    intro a
    simp only [promisedValue, isCooperative_cons, hc, and_false, ↓reduceIte]
  unfold oneShotValue actionProb expectedPayoff
  simp only [hprof, hnext, mul_add, Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    ring
  · rw [← Finset.sum_mul]
    have := sum_actionProb (fun j _ _ => Function.update α i (τ h ω) j) h ω
    unfold actionProb at this
    rw [this]
    simp only [expectedPayoff]
    ring

/-- The promised values are attained: the profile's one-shot value equals the promised value
after every history and lottery outcome. -/
theorem oneShotValue_nashReversionProfile (δ : ℝ) (i : ι) (h : History A Ω) (ω : Ω) :
    oneShotValue G δ (nashReversionProfile r α) i (promisedValue G L r α i) h ω =
      promisedValueAfter G L δ r α i h ω := by
  have hself := Function.update_eq_self i (nashReversionProfile r α)
  by_cases hc : IsCooperative r h
  · rw [← hself, oneShotValue_update_of_isCooperative G L r α δ i _ hc]
    have hw : (nashReversionProfile r α i h ω) = StdSimplex.single (r ω i) := by
      simp only [nashReversionProfile, hc, ↓reduceIte]
    rw [hw]
    rw [StdSimplex.weights_single, Finset.sum_eq_single (r ω i)]
    · simp [Function.update_eq_self, promisedValue, promisedValueAfter, isCooperative_cons, hc]
    · intro b _ hb
      rw [Finsupp.single_eq_of_ne hb, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [← hself, oneShotValue_update_of_not_isCooperative G L r α δ i _ hc]
    have hw : (nashReversionProfile r α i h ω) = α i := by
      simp only [nashReversionProfile, hc, ↓reduceIte]
    rw [hw, Function.update_eq_self]
    simp only [promisedValueAfter, hc, ↓reduceIte]
    ring

/-- **Exact expected payoffs of Nash reversion.** For every `0 ≤ δ < 1`, the expected
normalized payoff of the profile is the target payoff after cooperative histories and the stage
equilibrium payoff after the others; after the lottery outcome `ω` in the cooperative phase it is
`(1 - δ) * u i (r ω) + δ * x i`. -/
theorem value_nashReversionProfile {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (i : ι) :
    (∀ h, value G L δ (nashReversionProfile r α) i h = promisedValue G L r α i h) ∧
      ∀ h ω, valueAfter G L δ (nashReversionProfile r α) i h ω =
        promisedValueAfter G L δ r α i h ω :=
  value_eq_and_valueAfter_eq_of_oneShotValue_eq G L hδ0 hδ1 _ i _ _
    (sum_promisedValueAfter G L r α δ i) (abs_promisedValue_le G L r α i)
    (oneShotValue_nashReversionProfile G L r α δ i)

/-- For `0 ≤ δ < 1`, the expected normalized payoff of the whole game is exactly the target
payoff. -/
theorem value_nashReversionProfile_nil {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (i : ι) :
    value G L δ (nashReversionProfile r α) i [] = targetPayoff G L r i := by
  rw [(value_nashReversionProfile G L r α hδ0 hδ1 i).1]
  simp [promisedValue, isCooperative_nil]

/-- **Nash reversion is subgame perfect.** Let `α` be a mixed Nash equilibrium of the stage game
and `0 ≤ δ < 1`. Suppose that after every lottery outcome `ω` and for every action `b ≠ r ω i`
of every player `i`, the normalized one-period gain from deviating to `b` is at most the
discounted loss `δ * (x i - e i)` of reverting to the stage equilibrium. Then the profile is
subgame perfect. Deviations are arbitrary behavior strategies of the whole game, and the
punishment phase is checked as well. -/
theorem nashReversionProfile_isSubgamePerfect (hα : IsMixedNash G.payoff α) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hinc : ∀ i ω b, b ≠ r ω i →
      (1 - δ) * (G.payoff i (Function.update (r ω) i b) - G.payoff i (r ω)) ≤
        δ * (targetPayoff G L r i - expectedPayoff G.payoff α i)) :
    IsSubgamePerfect G L δ (nashReversionProfile r α) := by
  refine (isSubgamePerfect_of_oneShot G L hδ0 hδ1 (nashReversionProfile r α)
    (promisedValue G L r α) (promisedValueAfter G L δ r α)
    (fun i => |targetPayoff G L r i| + |expectedPayoff G.payoff α i|)
    (sum_promisedValueAfter G L r α δ) (abs_promisedValue_le G L r α)
    (oneShotValue_nashReversionProfile G L r α δ) fun i τ h ω => ?_).1
  by_cases hc : IsCooperative r h
  · rw [oneShotValue_update_of_isCooperative G L r α δ i τ hc]
    refine sum_mul_le_of_le (fun b => (τ h ω).weights_nonneg b) (τ h ω).total_of_fintype
      fun b => ?_
    by_cases hb : b = r ω i
    · subst hb
      simp [promisedValue, promisedValueAfter, isCooperative_cons, hc, Function.update_eq_self]
    · have hne : Function.update (r ω) i b ≠ r ω := by rwa [Ne, Function.update_eq_self_iff]
      simp only [promisedValue, promisedValueAfter, isCooperative_cons, hc, hne, false_and,
        ↓reduceIte]
      linarith [hinc i ω b hb]
  · rw [oneShotValue_update_of_not_isCooperative G L r α δ i τ hc]
    simp only [promisedValueAfter, hc, ↓reduceIte]
    nlinarith [hα i (τ h ω)]

/-- **The incentive condition is necessary.** Let `0 ≤ δ < 1`. If Nash reversion is subgame
perfect, then after every lottery outcome `ω`, deviating once from the recommendation to any
other action `b ≠ r ω i` and being punished forever does not pay. The condition is checked for
each realized recommendation, including recommendations of probability zero, not on average over
the lottery; `α` need not be an equilibrium. -/
theorem incentive_of_isSubgamePerfect {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hspe : IsSubgamePerfect G L δ (nashReversionProfile r α)) (i : ι) (ω : Ω) (b : A i)
    (hb : b ≠ r ω i) :
    (1 - δ) * (G.payoff i (Function.update (r ω) i b) - G.payoff i (r ω)) ≤
      δ * (targetPayoff G L r i - expectedPayoff G.payoff α i) := by
  set σ := nashReversionProfile r α with hσ
  let τ : History A Ω → Ω → StdSimplex ℝ (A i) := fun h' ω' =>
    match h' with
    | [] => StdSimplex.single b
    | p :: t => σ i (p :: t) ω'
  have hlater : ∀ (e : History A Ω) (p : Ω × (∀ j, A j)) j ω',
      Function.update σ i τ j (e ++ [p]) ω' = σ j (e ++ [p]) ω' := by
    intro e p j ω'
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      cases e <;> rfl
    · rw [Function.update_of_ne hj]
  have hnext : ∀ a, value G L δ (Function.update σ i τ) i [(ω, a)] =
      promisedValue G L r α i [(ω, a)] := by
    intro a
    rw [value_congr G L δ i [(ω, a)] fun e j ω' => hlater e (ω, a) j ω']
    exact (value_nashReversionProfile G L r α hδ0 hδ1 i).1 _
  have hdev := hspe i τ [] ω
  rw [valueAfter_eq_sum G L hδ0 hδ1, (value_nashReversionProfile G L r α hδ0 hδ1 i).2] at hdev
  simp only [hnext] at hdev
  change oneShotValue G δ (Function.update σ i τ) i (promisedValue G L r α i) [] ω ≤ _ at hdev
  rw [oneShotValue_update_of_isCooperative G L r α δ i τ (isCooperative_nil r)] at hdev
  have hτ : τ [] ω = StdSimplex.single b := rfl
  rw [hτ, StdSimplex.weights_single, Finset.sum_eq_single b] at hdev
  · have hne : Function.update (r ω) i b ≠ r ω := by rwa [Ne, Function.update_eq_self_iff]
    simp only [Finsupp.single_eq_same, one_mul, promisedValue, promisedValueAfter,
      isCooperative_cons, isCooperative_nil, hne, and_true, ↓reduceIte] at hdev
    linarith
  · intro b' _ hb'
    rw [Finsupp.single_eq_of_ne hb', zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- **Exact characterization.** For a mixed stage equilibrium `α` and `0 ≤ δ < 1`, Nash
reversion with the public lottery is subgame perfect exactly when, for every player, lottery
outcome and alternative action, the normalized one-period gain is at most the discounted loss
`δ * (x i - e i)`. -/
theorem isSubgamePerfect_nashReversionProfile_iff (hα : IsMixedNash G.payoff α) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsSubgamePerfect G L δ (nashReversionProfile r α) ↔ ∀ i ω b, b ≠ r ω i →
      (1 - δ) * (G.payoff i (Function.update (r ω) i b) - G.payoff i (r ω)) ≤
        δ * (targetPayoff G L r i - expectedPayoff G.payoff α i) :=
  ⟨fun h i ω b hb => incentive_of_isSubgamePerfect G L r α hδ0 hδ1 h i ω b hb,
    nashReversionProfile_isSubgamePerfect G L r α hα hδ0 hδ1⟩

/-- **Friedman's theorem with a public lottery.** If the target payoff strictly exceeds the
stage equilibrium payoff for every player, there is `δ₀ ∈ [0, 1)` such that for every
`δ₀ < δ < 1` Nash reversion is a subgame perfect equilibrium whose expected normalized payoff is
exactly the target. -/
theorem friedman_folk_theorem (hα : IsMixedNash G.payoff α)
    (hgt : ∀ i, expectedPayoff G.payoff α i < targetPayoff G L r i) :
    ∃ δ₀ : ℝ, 0 ≤ δ₀ ∧ δ₀ < 1 ∧ ∀ δ, δ₀ < δ → δ < 1 →
      IsSubgamePerfect G L δ (nashReversionProfile r α) ∧
        ∀ i, value G L δ (nashReversionProfile r α) i [] = targetPayoff G L r i := by
  set M : ι → ℝ := fun i => ∑ a, |G.payoff i a| with hM
  have hMb : ∀ i a, |G.payoff i a| ≤ M i := fun i a =>
    Finset.single_le_sum (f := fun a => |G.payoff i a|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ a)
  have hM0 : ∀ i, 0 ≤ M i := fun i => Finset.sum_nonneg fun a _ => abs_nonneg _
  set g : ι → ℝ := fun i => targetPayoff G L r i - expectedPayoff G.payoff α i with hg
  have hg0 : ∀ i, 0 < g i := fun i => sub_pos.mpr (hgt i)
  set d : ι → ℝ := fun i => 2 * M i / (2 * M i + g i) with hd
  have hd0 : ∀ i, 0 ≤ d i := fun i =>
    div_nonneg (by linarith [hM0 i]) (by linarith [hM0 i, hg0 i])
  have hd1 : ∀ i, d i < 1 := fun i =>
    (div_lt_one (by linarith [hM0 i, hg0 i])).mpr (by linarith [hg0 i])
  obtain ⟨δ₀, h0, h1, hle⟩ : ∃ δ₀ : ℝ, 0 ≤ δ₀ ∧ δ₀ < 1 ∧ ∀ i, d i ≤ δ₀ := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨0, le_rfl, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_max d
      exact ⟨d i₀, hd0 i₀, hd1 i₀, hi₀⟩
  refine ⟨δ₀, h0, h1, fun δ hδ hδ1 => ⟨?_, value_nashReversionProfile_nil G L r α
    (h0.trans hδ.le) hδ1⟩⟩
  refine nashReversionProfile_isSubgamePerfect G L r α hα (h0.trans hδ.le) hδ1 fun i ω b _ => ?_
  have hpos : 0 < 2 * M i + g i := by linarith [hM0 i, hg0 i]
  have hdi : 2 * M i < δ * (2 * M i + g i) := by
    have := lt_of_le_of_lt (hle i) hδ
    rwa [hd, div_lt_iff₀ hpos] at this
  have hdiff : G.payoff i (Function.update (r ω) i b) - G.payoff i (r ω) ≤ 2 * M i := by
    linarith [(abs_le.mp (hMb i (Function.update (r ω) i b))).2,
      (abs_le.mp (hMb i (r ω))).1]
  have h1δ : 0 ≤ 1 - δ := by linarith
  calc (1 - δ) * (G.payoff i (Function.update (r ω) i b) - G.payoff i (r ω))
      ≤ (1 - δ) * (2 * M i) := mul_le_mul_of_nonneg_left hdiff h1δ
    _ ≤ δ * g i := by nlinarith

end Values

/-- **Friedman's theorem for the convex hull.** Let `α` be a mixed Nash equilibrium of the
stage game with payoffs `e`, and let `x` be a convex combination of pure stage payoff vectors
with `e i < x i` for every player. Then a public lottery `L` over recommended pure profiles has
target payoff exactly `x`, and there is `δ₀ ∈ [0, 1)` such that for every `δ₀ < δ < 1` Nash
reversion with this lottery is a subgame perfect equilibrium with expected normalized payoff
`x`. The lottery `L` is part of the witness: it is chosen together with `x`, drawing each pure
profile with its convex weight. -/
theorem friedman_folk_theorem_convexHull (G : StrategicGame ι A) (α : ∀ i, StdSimplex ℝ (A i))
    (hα : IsMixedNash G.payoff α) (x : ι → ℝ)
    (hx : x ∈ convexHull ℝ (Set.range fun a : (∀ i, A i) => fun i => G.payoff i a))
    (hgt : ∀ i, expectedPayoff G.payoff α i < x i) :
    ∃ L : StdSimplex ℝ (∀ i, A i), (∀ i, targetPayoff G L id i = x i) ∧
      ∃ δ₀ : ℝ, 0 ≤ δ₀ ∧ δ₀ < 1 ∧ ∀ δ, δ₀ < δ → δ < 1 →
        IsSubgamePerfect G L δ (nashReversionProfile id α) ∧
          ∀ i, value G L δ (nashReversionProfile id α) i [] = x i := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, hw0, hw1, hxw⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination s _ w hw1] at hxw
  set μ : (∀ i, A i) → ℝ := fun a => if a ∈ s then w a else 0 with hμ
  have hμ0 : ∀ a, 0 ≤ μ a := fun a => by
    simp only [hμ]; split_ifs with ha
    · exact hw0 a ha
    · exact le_rfl
  have hμsum : ∑ a, μ a = 1 := by
    simp only [hμ, Finset.sum_ite_mem, Finset.univ_inter, hw1]
  let L : StdSimplex ℝ (∀ i, A i) :=
    { weights := Finsupp.equivFunOnFinite.symm μ
      nonneg := fun a => by simpa using hμ0 a
      total := by simpa [Finsupp.sum_fintype] using hμsum }
  have hLw : ∀ a, L.weights a = μ a := fun a => rfl
  have htarget : ∀ i, targetPayoff G L id i = x i := by
    intro i
    have := congrFun hxw i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this, targetPayoff]
    simp only [hLw, hμ, id, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  refine ⟨L, htarget, ?_⟩
  obtain ⟨δ₀, h0, h1, hδ⟩ := friedman_folk_theorem G L id α hα fun i => by
    rw [htarget i]; exact hgt i
  exact ⟨δ₀, h0, h1, fun δ hδ₀ hδ1 => ⟨(hδ δ hδ₀ hδ1).1, fun i => by
    rw [(hδ δ hδ₀ hδ1).2 i, htarget i]⟩⟩

end MathlibExt.GameTheory.FriedmanFolkTheorem
