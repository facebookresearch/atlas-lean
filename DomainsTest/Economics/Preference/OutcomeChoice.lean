/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Preference.OutcomeChoice
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Worked examples: best responses over outcomes and expected welfare

Fixtures and exercises for `Domains.Economics.Preference.OutcomeChoice`, public so that a teaching
client can import the figures and the exercise theorems.

* `OutcomeChoice.Example`: one preference family `pref` on allocations of two goods to two people,
  with additive valuations (`FairDivision.Indivisible.value`). In the claiming game each person
  claims a good; distinct claims are granted and a clash gives both goods to person `0`. Person
  `1`'s best reply avoids person `0`'s claim, person `0`'s matches person `1`'s, and there is no
  pure Nash equilibrium. Among the allocations giving each person one good the two people choose
  differently, and person `0`'s favorite allocation is infeasible. Unit-weight welfare ranks them
  one way and, after tripling person `1`'s utility, the other way; a one-third/two-thirds lottery
  lies strictly between in both scales.
* `OutcomeChoice.OneGood`: one good wanted by two people with unequal values. Each person's choice
  is to receive it; a fair lottery and a positive rescaling of one person's utility reverse the
  welfare ranking without changing either person's ranking.

Positive interpersonal scales are not determined by ordinal preferences; compare the
transferable-payoff assumption of M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT
Press, 1994, §13.1.
-/

namespace MathlibExt.Economics.Preference

open Function GameTheory ExpectedUtility Convexity

/-! ### Two goods: one preference family for a game and an allocation problem -/

namespace OutcomeChoice.Example

open FairDivision.Indivisible

/-- Additive valuations of two goods by two people: person `0` values good `0` at `3` and good `1`
at `1`; person `1` values good `0` at `2` and good `1` at `1`. -/
def val : Fin 2 → Fin 2 → ℝ :=
  ![![3, 1], ![2, 1]]

/-- An outcome is an allocation of the two goods: good `g` goes to person `A g`. -/
abbrev Alloc : Type :=
  Fin 2 → Fin 2

/-- Person `i`'s utility of an allocation: the additive value of `i`'s own bundle. -/
def util (i : Fin 2) (A : Alloc) : ℝ :=
  value val A i

/-- The preference family used in both domains: person `i` ranks allocations by `util i`. -/
def pref (i : Fin 2) : Preference Alloc :=
  ofUtility (util i)

theorem pref_represents (i : Fin 2) : (pref i).Represents (util i) :=
  represents_ofUtility _

theorem util_apply (i : Fin 2) (A : Alloc) :
    util i A = (if A 0 = i then val i 0 else 0) + (if A 1 = i then val i 1 else 0) := by
  simp [util, value, bundleValue, bundle, Finset.sum_filter, Fin.sum_univ_two]

/-- Good `0` to person `0` and good `1` to person `1`. -/
def allocKeep : Alloc :=
  ![0, 1]

/-- Good `0` to person `1` and good `1` to person `0`. -/
def allocSwap : Alloc :=
  ![1, 0]

/-- Both goods to person `0`. -/
def allocClash : Alloc :=
  fun _ => 0

theorem util_allocKeep : util 0 allocKeep = 3 ∧ util 1 allocKeep = 1 := by
  simp [util_apply, allocKeep, val]

theorem util_allocSwap : util 0 allocSwap = 1 ∧ util 1 allocSwap = 2 := by
  simp [util_apply, allocSwap, val]

theorem util_allocClash : util 0 allocClash = 4 ∧ util 1 allocClash = 0 := by
  simp [util_apply, allocClash, val]
  norm_num

/-- The claiming rule: person `i` claims good `σ i`. Distinct claims are granted; when both claim
the same good, person `0` receives both goods. -/
def claimOutcome (σ : Fin 2 → Fin 2) : Alloc :=
  fun g => if σ 0 = σ 1 then 0 else if g = σ 0 then 0 else 1

/-- The claiming game: payoffs are the utilities of the claimed allocation. -/
def claimGame : StrategicGame (Fin 2) (fun _ => Fin 2) :=
  ofOutcome util claimOutcome fun _ => ⟨0⟩

theorem claimGame_isBestResponse_iff (i : Fin 2) (σ : Fin 2 → Fin 2) (s : Fin 2) :
    claimGame.IsBestResponse i σ s ↔ IsOutcomeBestResponse pref claimOutcome i σ s :=
  isBestResponse_iff_isOutcomeBestResponse pref_represents (fun _ _ => rfl) i σ s

private theorem fin_two_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

/-- Person `1`'s best reply avoids person `0`'s claim. -/
theorem bestResponses_one {σ : Fin 2 → Fin 2} {a : Fin 2} (h : σ 0 = a) :
    bestResponsesOn pref claimOutcome 1 σ Set.univ = {1 - a} := by
  rw [bestResponsesOn_eq_utilityChoice (pref_represents 1)]
  ext s
  simp only [utilityChoice, Set.mem_univ, true_and, forall_const, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  rcases fin_two_cases a with rfl | rfl <;> rcases fin_two_cases s with rfl | rfl <;>
    simp [util_apply, claimOutcome, h, val, Fin.forall_fin_two]

/-- Person `0`'s best reply matches person `1`'s claim. -/
theorem bestResponses_zero {σ : Fin 2 → Fin 2} {b : Fin 2} (h : σ 1 = b) :
    bestResponsesOn pref claimOutcome 0 σ Set.univ = {b} := by
  rw [bestResponsesOn_eq_utilityChoice (pref_represents 0)]
  ext s
  simp only [utilityChoice, Set.mem_univ, true_and, forall_const, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  rcases fin_two_cases b with rfl | rfl <;> rcases fin_two_cases s with rfl | rfl <;>
    simp [util_apply, claimOutcome, h, val, Fin.forall_fin_two]

/-- The claiming game has no pure Nash equilibrium. -/
theorem claimGame_not_isNash (σ : Fin 2 → Fin 2) : ¬ claimGame.IsNash σ := by
  rw [isNash_iff_forall_isOutcomeBestResponse pref_represents (fun _ _ => rfl)]
  intro hN
  have h0 := (isOutcomeBestResponse_iff_mem_bestResponsesOn _ _ _ _ _).1 (hN 0)
  have h1 := (isOutcomeBestResponse_iff_mem_bestResponsesOn _ _ _ _ _).1 (hN 1)
  rw [bestResponses_zero rfl, Set.mem_singleton_iff] at h0
  rw [bestResponses_one rfl, Set.mem_singleton_iff] at h1
  rcases fin_two_cases (σ 0) with h | h <;> rw [h] at h0 h1 <;> rw [h1] at h0 <;> simp at h0

/-- Feasible allocations when each person must receive exactly one good. -/
def oneEach : Set Alloc :=
  {A | ∀ i, (bundle A i).card = 1}

theorem oneEach_eq : oneEach = {allocKeep, allocSwap} := by
  ext A
  simp only [oneEach, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert A
  decide

/-- Interpersonal scales that triple person `1`'s utility. -/
def scale : Fin 2 → ℝ :=
  ![1, 3]

/-- A lottery giving `allocKeep` with probability `1/3` and `allocSwap` with probability `2/3`. -/
noncomputable def lottery : StdSimplex ℝ Alloc :=
  mix (1 / 3) (by norm_num) (by norm_num) (StdSimplex.single allocKeep)
    (StdSimplex.single allocSwap)

theorem expectedUtility_util_lottery :
    expectedUtility (util 0) lottery = 5 / 3 ∧ expectedUtility (util 1) lottery = 5 / 3 := by
  simp only [lottery, expectedUtility_mix, expectedUtility_single, util_allocKeep.1,
    util_allocKeep.2, util_allocSwap.1, util_allocSwap.2]
  constructor <;> norm_num

/-- **The two people choose differently from the feasible menu**, and person `0`'s overall best
allocation is infeasible. -/
theorem choice_oneEach :
    (pref 0).choice oneEach = {allocKeep} ∧ (pref 1).choice oneEach = {allocSwap} ∧
      allocClash ∉ oneEach ∧ ∀ A ∈ oneEach, util 0 A < util 0 allocClash := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(pref_represents 0).choice_eq_utilityChoice, oneEach_eq]
    ext A
    simp only [utilityChoice, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      forall_eq_or_imp, forall_eq, util_allocKeep.1, util_allocSwap.1]
    constructor
    · rintro ⟨rfl | rfl, h, -⟩
      · rfl
      · rw [util_allocSwap.1] at h
        norm_num at h
    · rintro rfl
      rw [util_allocKeep.1]
      norm_num
  · rw [(pref_represents 1).choice_eq_utilityChoice, oneEach_eq]
    ext A
    simp only [utilityChoice, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      forall_eq_or_imp, forall_eq, util_allocKeep.2, util_allocSwap.2]
    constructor
    · rintro ⟨rfl | rfl, -, h⟩
      · rw [util_allocKeep.2] at h
        norm_num at h
      · rfl
    · rintro rfl
      rw [util_allocSwap.2]
      norm_num
  · rw [oneEach_eq]
    decide
  · rw [oneEach_eq]
    rintro A (rfl | rfl) <;> norm_num [util_allocKeep.1, util_allocSwap.1, util_allocClash.1]

/-- **Welfare ranking reversal by interpersonal scale.** Both `util i` and `scale i * util i`
represent `pref i`, so no person's ranking changes. Unit-weight welfare ranks `allocSwap` below the
lottery and the lottery below `allocKeep`; with `scale`, the order is reversed. The expected
welfares are the weighted sums of individual expected utilities, `10/3` and `20/3`. -/
theorem welfare_ranking_reverses :
    (∀ i, (pref i).Represents (util i) ∧ (pref i).Represents fun A => scale i * util i A) ∧
      expectedUtility (welfare 1 util) lottery = 10 / 3 ∧
      expectedUtility (welfare scale util) lottery = 20 / 3 ∧
      welfare 1 util allocSwap < expectedUtility (welfare 1 util) lottery ∧
      expectedUtility (welfare 1 util) lottery < welfare 1 util allocKeep ∧
      welfare scale util allocKeep < expectedUtility (welfare scale util) lottery ∧
      expectedUtility (welfare scale util) lottery < welfare scale util allocSwap := by
  have hpos : ∀ i, 0 < scale i := by
    intro i
    rcases fin_two_cases i with rfl | rfl <;> norm_num [scale]
  have e1 : expectedUtility (welfare 1 util) lottery = 10 / 3 := by
    rw [expectedUtility_welfare, Fin.sum_univ_two, expectedUtility_util_lottery.1,
      expectedUtility_util_lottery.2]
    norm_num
  have e2 : expectedUtility (welfare scale util) lottery = 20 / 3 := by
    rw [expectedUtility_welfare, Fin.sum_univ_two, expectedUtility_util_lottery.1,
      expectedUtility_util_lottery.2]
    norm_num [scale]
  refine ⟨fun i => ⟨pref_represents i, (pref_represents i).const_mul (hpos i)⟩, e1, e2, ?_⟩
  simp only [e1, e2, welfare, Fin.sum_univ_two, util_allocKeep.1, util_allocKeep.2,
    util_allocSwap.1, util_allocSwap.2]
  norm_num [scale]


/-! #### Exercises on the two-good fixture -/

/-- A game given by costs, the negatives of the utilities of the claimed allocation. -/
noncomputable def costGame : StrategicGame (Fin 2) (fun _ => Fin 2) :=
  StrategicGame.ofCost (fun i σ => -util i (claimOutcome σ)) fun _ => ⟨0⟩

/-- The cost game has the best responses of `claimGame`, through the cost-view bridge. -/
theorem costGame_isBestResponse_iff (i : Fin 2) (σ : Fin 2 → Fin 2) (s : Fin 2) :
    costGame.IsBestResponse i σ s ↔ claimGame.IsBestResponse i σ s := by
  rw [claimGame_isBestResponse_iff]
  refine isBestResponse_iff_isOutcomeBestResponse_of_cost (k := fun i x => -util i x)
    (fun i x y => by simpa using pref_represents i x y) (fun i σ => ?_) i σ s
  rw [costGame, StrategicGame.cost_ofCost]

-- A pullback compares actions by the outcomes they reach.
example : (pref 0).comap (fun t : Fin 2 => claimOutcome ![t, 1]) |>.R 1 0 := by
  change util 0 (claimOutcome ![0, 1]) ≤ util 0 (claimOutcome ![1, 1])
  simp [util_apply, claimOutcome, val]

-- A map that identifies alternatives makes them indifferent under the pullback.
example : ((pref 1).comap fun _ : Fin 2 => allocKeep).Indiff 0 1 :=
  ⟨le_rfl, le_rfl⟩

-- Week 11. Changes of unequal coordinates commute.
example (σ : Fin 2 → Fin 2) (a b : Fin 2) :
    update (update σ 0 a) 1 b = update (update σ 1 b) 0 a :=
  update_comm (β := fun _ : Fin 2 => Fin 2) (by decide) a b σ

-- Two changes of the same coordinate need not commute: the last one wins.
example : update (update (![0, 0] : Fin 2 → Fin 2) 0 0) 0 1 ≠
    update (update (![0, 0] : Fin 2 → Fin 2) 0 1) 0 0 := by decide

-- Payoffs are coupled: person `1`'s change alters person `0`'s payoff.
example : claimGame.payoff 0 ![0, 0] = 4 ∧
    claimGame.payoff 0 (update (![0, 0] : Fin 2 → Fin 2) 1 1) = 3 := by
  constructor
  · change util 0 (claimOutcome ![0, 0]) = 4
    simp [util_apply, claimOutcome, val]
    norm_num
  · change util 0 (claimOutcome (update ![0, 0] 1 1)) = 3
    simp [util_apply, claimOutcome, val]

/-- A real two-by-two payoff table separates as a row term plus a column term if and only if
its cross-difference vanishes. No symmetry or monotonicity is assumed. -/
theorem separable_iff_cross_difference (U : Fin 2 → Fin 2 → ℝ) :
    (∃ f g : Fin 2 → ℝ, ∀ i j, U i j = f i + g j) ↔
      U 1 1 - U 1 0 - U 0 1 + U 0 0 = 0 := by
  constructor
  · rintro ⟨f, g, h⟩
    simp only [h]
    ring
  · intro h
    refine ⟨fun i => U i 0, fun j => U 0 j - U 0 0, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp <;> linarith

/-- The two payoffs of the claim game have cross-differences `4` and `-3`, respectively. -/
theorem claim_payoff_cross_differences :
    let U := fun (i a b : Fin 2) => claimGame.payoff i ![a, b]
    U 0 1 1 - U 0 1 0 - U 0 0 1 + U 0 0 0 = 4 ∧
      U 1 1 1 - U 1 1 0 - U 1 0 1 + U 1 0 0 = -3 := by
  norm_num [claimGame, MathlibExt.Economics.Preference.ofOutcome, util_apply, claimOutcome, val]

-- The additive aggregate of claimed-good values changes by the one coordinate difference.
example : ∑ j, val j (update (![0, 0] : Fin 2 → Fin 2) 0 1 j) = 3 := by
  rw [sum_apply_update (fun j a => val j a)]
  simp [Fin.sum_univ_two, val]
  norm_num

-- A finite change: both coordinates move.
example : ∑ j, val j ((![1, 1] : Fin 2 → Fin 2) j) - ∑ j, val j ((![0, 0] : Fin 2 → Fin 2) j) =
    -3 := by
  rw [sum_sub_sum_eq_sum_of_eqOn_compl (fun j a => val j a) Finset.univ
    (fun j hj => absurd (Finset.mem_univ j) hj)]
  simp [Fin.sum_univ_two, val]
  norm_num

-- Week 12. The genuine `StrategicGame.IsBestResponse`: claiming good `1` is a best reply to a
-- claim of good `0`; claiming good `0` is not.
example : claimGame.IsBestResponse 1 ![0, 0] 1 ∧ ¬ claimGame.IsBestResponse 1 ![0, 0] 0 := by
  simp only [claimGame_isBestResponse_iff, isOutcomeBestResponse_iff_mem_bestResponsesOn,
    bestResponses_one (σ := ![0, 0]) rfl, Set.mem_singleton_iff]
  decide

-- The same kind of verdict read directly as a choice from the pulled-back preference.
example : claimGame.IsBestResponse 0 ![1, 1] 1 := by
  rw [isBestResponse_iff_mem_bestResponsesOn pref_represents (fun _ _ => rfl),
    bestResponses_zero (σ := ![1, 1]) rfl]
  rfl

-- The cost view: a best response minimizes cost.
example : ∀ t : Fin 2,
    claimGame.cost 1 (update ![0, 0] 1 1) ≤ claimGame.cost 1 (update ![0, 0] 1 t) :=
  (isBestResponse_iff_cost_le claimGame 1 ![0, 0] 1).1 <| by
    rw [claimGame_isBestResponse_iff, isOutcomeBestResponse_iff_mem_bestResponsesOn,
      bestResponses_one (σ := ![0, 0]) rfl]
    rfl

-- Finite nonempty menus have a best response; the empty menu has none.
example (σ : Fin 2 → Fin 2) (i : Fin 2) :
    (bestResponsesOn pref claimOutcome i σ {0, 1}).Nonempty :=
  bestResponsesOn_nonempty _ _ _ _ (Set.toFinite _) ⟨0, by simp⟩

example (σ : Fin 2 → Fin 2) (i : Fin 2) : bestResponsesOn pref claimOutcome i σ ∅ = ∅ := by
  ext s
  simp [bestResponsesOn, choice, PreferenceRelation.choice]

example (σ : Fin 2 → Fin 2) (i : Fin 2) : ∃ s, IsOutcomeBestResponse pref claimOutcome i σ s :=
  exists_isOutcomeBestResponse (S := fun _ : Fin 2 => Fin 2) pref claimOutcome i σ

-- A tie: when own actions do not affect the outcome, every action is a best response.
example (σ : Fin 2 → Fin 2) :
    bestResponsesOn pref (fun _ => allocKeep) 0 σ Set.univ = Set.univ := by
  ext s
  simp [bestResponsesOn, choice, PreferenceRelation.choice, pref, ofUtility]

-- Best responses depend only on the opponent's coordinate.
example : bestResponsesOn pref claimOutcome 1 ![0, 1] Set.univ =
    bestResponsesOn pref claimOutcome 1 ![0, 0] Set.univ := by
  rw [← bestResponsesOn_update_self pref claimOutcome 1 ![0, 0] 1]
  congr 1
  funext j
  fin_cases j <;> rfl

-- Week 13. The game's outcomes are feasible exactly when the claims differ.
example : ∀ σ : Fin 2 → Fin 2,
    (∀ i, (bundle (claimOutcome σ) i).card = 1) ↔ σ 0 ≠ σ 1 := by
  decide

-- Unit-weight welfare is the library's social welfare.
example : socialWelfare val allocKeep = 4 ∧ socialWelfare val allocSwap = 3 := by
  rw [← welfare_one_value, ← welfare_one_value]
  obtain ⟨h1, h2⟩ := util_allocKeep
  obtain ⟨h3, h4⟩ := util_allocSwap
  simp only [welfare, Fin.sum_univ_two, one_mul]
  exact ⟨by rw [← util, ← util, h1, h2]; norm_num, by rw [← util, ← util, h3, h4]; norm_num⟩

-- Expected social welfare is the sum of the individual expectations.
example : expectedUtility (fun A => ∑ i, util i A) lottery = 10 / 3 := by
  rw [expectedUtility_sum, Fin.sum_univ_two, expectedUtility_util_lottery.1,
    expectedUtility_util_lottery.2]
  norm_num

end OutcomeChoice.Example

/-! ### One good, two competing people -/

namespace OutcomeChoice.OneGood

open FairDivision.Indivisible

/-- A single good, valued at `2` by person `0` and at `1` by person `1`. -/
def val : Fin 2 → Fin 1 → ℝ :=
  ![![2], ![1]]

/-- An allocation of the single good. -/
abbrev Alloc : Type :=
  Fin 1 → Fin 2

/-- Person `i`'s utility of an allocation: the value of `i`'s bundle. -/
def util (i : Fin 2) (A : Alloc) : ℝ :=
  value val A i

/-- Person `i` ranks allocations by `util i`. -/
def pref (i : Fin 2) : Preference Alloc :=
  ofUtility (util i)

theorem pref_represents (i : Fin 2) : (pref i).Represents (util i) :=
  represents_ofUtility _

/-- The good goes to person `0`. -/
def toZero : Alloc :=
  fun _ => 0

/-- The good goes to person `1`. -/
def toOne : Alloc :=
  fun _ => 1

/-- Every allocation gives the good to person `0` or to person `1`. -/
theorem forall_alloc {q : Alloc → Prop} : (∀ A, q A) ↔ q toZero ∧ q toOne := by
  refine ⟨fun h => ⟨h _, h _⟩, fun h A => ?_⟩
  have hA : A = toZero ∨ A = toOne := by
    have h0 : A 0 = 0 ∨ A 0 = 1 := by
      generalize A 0 = a
      fin_cases a <;> simp
    rcases h0 with h0 | h0
    · exact Or.inl (funext fun g => by rw [Subsingleton.elim g 0, h0]; rfl)
    · exact Or.inr (funext fun g => by rw [Subsingleton.elim g 0, h0]; rfl)
  rcases hA with rfl | rfl
  exacts [h.1, h.2]

theorem util_values :
    util 0 toZero = 2 ∧ util 1 toZero = 0 ∧ util 0 toOne = 0 ∧ util 1 toOne = 1 := by
  simp [util, value, bundleValue, bundle, toZero, toOne, val]

/-- **The people compete for the good**: each one's choice among all allocations is to receive
it. -/
theorem choice_univ :
    (pref 0).choice Set.univ = {toZero} ∧ (pref 1).choice Set.univ = {toOne} := by
  obtain ⟨h1, h2, h3, h4⟩ := util_values
  have hne : toZero ≠ toOne := by decide
  constructor
  · rw [(pref_represents 0).choice_eq_utilityChoice]
    ext A
    simp only [utilityChoice, Set.mem_univ, true_and, forall_const, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    revert A
    rw [forall_alloc]
    simp only [forall_alloc, h1, h3, hne.symm]
    norm_num
  · rw [(pref_represents 1).choice_eq_utilityChoice]
    ext A
    simp only [utilityChoice, Set.mem_univ, true_and, forall_const, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    revert A
    rw [forall_alloc]
    simp only [forall_alloc, h2, h4, hne]
    norm_num

/-- Interpersonal scales that triple person `1`'s utility. -/
def scale : Fin 2 → ℝ :=
  ![1, 3]

/-- A fair coin decides who receives the good. -/
noncomputable def lottery : StdSimplex ℝ Alloc :=
  mix (1 / 2) (by norm_num) (by norm_num) (StdSimplex.single toZero) (StdSimplex.single toOne)

/-- **Welfare ranking reversal with one good.** Both `util i` and `scale i * util i` represent
`pref i`. Unit-weight welfare ranks giving the good to person `1` below the fair lottery and the
lottery below giving it to person `0`; tripling person `1`'s utility reverses the order. The
expected welfares, `3/2` and `5/2`, are weighted sums of the individual expectations `1` and
`1/2`. -/
theorem welfare_ranking_reverses :
    (∀ i, (pref i).Represents (util i) ∧ (pref i).Represents fun A => scale i * util i A) ∧
      expectedUtility (welfare 1 util) lottery = 3 / 2 ∧
      expectedUtility (welfare scale util) lottery = 5 / 2 ∧
      welfare 1 util toOne < expectedUtility (welfare 1 util) lottery ∧
      expectedUtility (welfare 1 util) lottery < welfare 1 util toZero ∧
      welfare scale util toZero < expectedUtility (welfare scale util) lottery ∧
      expectedUtility (welfare scale util) lottery < welfare scale util toOne := by
  obtain ⟨h1, h2, h3, h4⟩ := util_values
  have hpos : ∀ i, 0 < scale i := by
    intro i
    fin_cases i <;> norm_num [scale]
  have e0 : expectedUtility (util 0) lottery = 1 := by
    rw [lottery, expectedUtility_mix, expectedUtility_single, expectedUtility_single, h1, h3]
    norm_num
  have e1 : expectedUtility (util 1) lottery = 1 / 2 := by
    rw [lottery, expectedUtility_mix, expectedUtility_single, expectedUtility_single, h2, h4]
    norm_num
  have w1 : expectedUtility (welfare 1 util) lottery = 3 / 2 := by
    rw [expectedUtility_welfare, Fin.sum_univ_two, e0, e1]
    norm_num
  have w2 : expectedUtility (welfare scale util) lottery = 5 / 2 := by
    rw [expectedUtility_welfare, Fin.sum_univ_two, e0, e1]
    norm_num [scale]
  refine ⟨fun i => ⟨pref_represents i, (pref_represents i).const_mul (hpos i)⟩, w1, w2, ?_⟩
  simp only [w1, w2, welfare, Fin.sum_univ_two, h1, h2, h3, h4]
  norm_num [scale]

end OutcomeChoice.OneGood

end MathlibExt.Economics.Preference
