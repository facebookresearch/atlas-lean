/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GameTheory.PotentialGameNormalForm
import MathlibExt.GameTheory.UnilateralPath

/-! # Exercise clients: neutral best-response cycles, congestion, local versus global

Deterministic two-player examples for weeks 12–13 (potential games, improvement paths and
congestion games). Every exercise is checked against the library's general theorems rather than
a table alone.

## Week 12: a constant game cycles through best replies

In `zeroGame` every payoff is zero. Every constant is an exact potential
(`zeroGame_isExactPotential`), and conversely every exact potential is constant
(`zeroGame_potential_eq`). Even so, play can cycle forever: `neutralCycle` is a simple closed
unilateral path of four steps through all four profiles, with the movers alternating, and each
step is a change of the mover's action to a best response (`neutralCycle_isBestResponse`). The
periodic sequence `neutralPlay` repeats the cycle, never stays put and changes strategy at every
step (`neutralPlay_step`, `neutralPlay_ne_succ`). This does not contradict the finite improvement
property (Monderer–Shapley 1996, Lemma 2.3, here
`PotentialGame.IsExactPotential.wellFounded_improvingMove`): none of these steps is a *strict*
improvement (`zeroGame_not_improvingMove`), whereas the weak best-response-change relation is not
well-founded (`not_wellFounded_bestResponseChange`).

## Week 13: an actual congestion game

`congestion` is a `PotentialGame.CongestionGame` with two players A = `0`, B = `1` and two
resources `0`, `1` (resources 1 and 2 in the exercise) with delays
`c₁(1) = 2, c₁(2) = 5, c₂(1) = 1, c₂(2) = 4`. A chooses `{1}` (action `0`) or `{2}` (action `1`);
B chooses `{2}` (action `0`) or `{1, 2}` (action `1`). The costs at the four profiles are
`(2,1), (5,6), (4,4), (4,6)` and Rosenthal's potential takes the values `3, 8, 5, 7`
(`cost_table`, `potential_table`), consistent with Rosenthal's theorem
`PotentialGame.CongestionGame.isExactPotential_potential`. From the profile of potential `7`,
B's move to `{2}` and then A's move to `{1}` are strict improvements along which the potential
falls `7 → 5 → 3` (`potential_strictPath`, from
`PotentialGame.IsExactPotential.lt_of_improvingMove`).
The endpoint minimises the potential, hence is a pure Nash equilibrium
(`PotentialGame.IsExactPotential.isPureNash_of_forall_le`), and it is the unique one
(`isPureNash_iff`). The path is a maximal improvement path, and by
`maximal_improvement_path_last_is_nash` every maximal improvement path, from any start, ends there
(`getLast_eq_of_isMaximalImprovementPath`); one exists from every start
(`exists_isMaximalImprovementPath`). An unrestricted unilateral move can instead raise the
potential (`unrestricted_move_raises_potential`).

## Local versus global

In the common-payoff `coordination` game with payoffs `2` at `(0,0)` and `1` at `(1,1)`, the
profile `(1,1)` is a pure Nash equilibrium and a local minimum of the exact potential minus the
common payoff, and it is the endpoint of the maximal improvement path `coordPath`, yet it does not
minimise the potential globally (`coord_local_not_global`).

## References

* D. Monderer and L. S. Shapley, "Potential games", Games Econom. Behav. 14 (1996), 124–143,
  §2 (Lemmas 2.3 and 2.5) and §3 (Theorem 3.1).
* R. W. Rosenthal, "A class of games possessing pure-strategy Nash equilibria",
  Int. J. Game Theory 2 (1973), 65–67.
-/

namespace MathlibExtTest.GameTheory.CongestionAndNeutralMoves

open MathlibExt.GameTheory

/-! ## Two-by-two profiles -/

/-- The profile in which player `0` plays `a` and player `1` plays `b`. -/
def prof (a b : Fin 2) : ∀ _ : Fin 2, Fin 2 := ![a, b]

@[simp] theorem prof_zero (a b : Fin 2) : prof a b 0 = a := rfl

@[simp] theorem prof_one (a b : Fin 2) : prof a b 1 = b := rfl

/-- Every profile is one of the four named profiles. -/
theorem profile_cases :
    ∀ t : ∀ _ : Fin 2, Fin 2, t = prof 0 0 ∨ t = prof 0 1 ∨ t = prof 1 0 ∨ t = prof 1 1 := by
  decide

theorem update_prof_zero : ∀ a b c : Fin 2, Function.update (prof a b) 0 c = prof c b := by
  decide

theorem update_prof_one : ∀ a b c : Fin 2, Function.update (prof a b) 1 c = prof a c := by
  decide

theorem fin_two_cases : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide

/-- A nonempty improvement path that ends at a pure Nash equilibrium is maximal. -/
theorem isMaximalImprovementPath_of_last {c : Fin 2 → (∀ _ : Fin 2, Fin 2) → ℝ}
    {path : List (∀ _ : Fin 2, Fin 2)} {s : ∀ _ : Fin 2, Fin 2} (hne : path ≠ [])
    (hpath : IsImprovementPath c path) (hlast : path.getLast? = some s) (hs : IsPureNash c s) :
    IsMaximalImprovementPath c path := by
  refine ⟨hne, hpath, fun s' h => ?_⟩
  obtain ⟨i, a, rfl, hlt⟩ := (List.isChain_append.mp h).2.2 s hlast s' rfl
  have := hs i a
  linarith

/-! ## Week 12: the constant game and a neutral best-response cycle -/

/-- Two players with two actions each and every payoff zero. -/
def zeroGame : StrategicGame (Fin 2) (fun _ => Fin 2) where
  payoff _ _ := 0
  strategy_nonempty _ := inferInstance

@[simp] theorem zeroGame_cost (i : Fin 2) (s : ∀ _ : Fin 2, Fin 2) : zeroGame.cost i s = 0 := by
  simp [StrategicGame.cost_eq, zeroGame]

/-- Every constant is an exact potential of the zero game. -/
theorem zeroGame_isExactPotential (k : ℝ) :
    PotentialGame.IsExactPotential zeroGame.cost (fun _ => k) := by
  intro s i a
  simp

/-- Conversely, every exact potential of the zero game is constant: unilateral moves connect
all four profiles and leave an exact potential unchanged. -/
theorem zeroGame_potential_eq {Φ : (∀ _ : Fin 2, Fin 2) → ℝ}
    (hΦ : PotentialGame.IsExactPotential zeroGame.cost Φ) (s : ∀ _ : Fin 2, Fin 2) :
    Φ s = Φ (prof 0 0) := by
  have h₁ := hΦ (prof 0 0) 0 1
  have h₂ := hΦ (prof 0 0) 1 1
  have h₃ := hΦ (prof 1 0) 1 1
  simp only [update_prof_zero, update_prof_one, zeroGame_cost] at h₁ h₂ h₃
  rcases profile_cases s with rfl | rfl | rfl | rfl <;> linarith

/-- Every profile of the zero game is a Nash equilibrium. -/
theorem zeroGame_isNash (s : ∀ _ : Fin 2, Fin 2) : zeroGame.IsNash s := by
  intro i t
  simp [zeroGame]

/-- No unilateral move of the zero game is a strict improvement. -/
theorem zeroGame_not_improvingMove (s t : ∀ _ : Fin 2, Fin 2) :
    ¬ PotentialGame.ImprovingMove zeroGame.cost t s := by
  rintro ⟨i, a, -, h⟩
  simp at h

/-- The finite improvement property of the zero game, from the general theorem. -/
theorem zeroGame_wellFounded_improvingMove :
    WellFounded (PotentialGame.ImprovingMove zeroGame.cost) :=
  (zeroGame_isExactPotential 0).wellFounded_improvingMove

/-- The profiles of the cycle `(0,0) → (1,0) → (1,1) → (0,1) → (0,0)`. -/
def cycleProfile : Fin 5 → ∀ _ : Fin 2, Fin 2 :=
  ![prof 0 0, prof 1 0, prof 1 1, prof 0 1, prof 0 0]

/-- The movers of the cycle alternate: `0, 1, 0, 1`. -/
def cycleMover : Fin 4 → Fin 2 := ![0, 1, 0, 1]

/-- The four-step neutral cycle as a unilateral path. -/
def neutralCycle : UnilateralPath (fun _ : Fin 2 => Fin 2) 4 where
  profile := cycleProfile
  mover := cycleMover
  step := by
    unfold IsUnilateralStep
    decide

/-- The cycle is closed and visits four distinct profiles. -/
theorem neutralCycle_isSimpleClosed : neutralCycle.IsSimpleClosed := by
  rw [UnilateralPath.isSimpleClosed_iff, UnilateralPath.isClosed_iff]
  decide

/-- The movers strictly alternate. -/
theorem neutralCycle_alternates (k : Fin 3) :
    neutralCycle.mover k.castSucc ≠ neutralCycle.mover k.succ := by
  revert k
  decide

/-- Each step of the cycle changes the mover's action, and only the mover's action, to a best
response against the profile before the step. -/
theorem neutralCycle_isBestResponse (k : Fin 4) :
    neutralCycle.profile k.succ =
        Function.update (neutralCycle.profile k.castSucc) (neutralCycle.mover k)
          (neutralCycle.profile k.succ (neutralCycle.mover k)) ∧
      neutralCycle.profile k.succ (neutralCycle.mover k) ≠
        neutralCycle.profile k.castSucc (neutralCycle.mover k) ∧
      zeroGame.IsBestResponse (neutralCycle.mover k) (neutralCycle.profile k.castSucc)
        (neutralCycle.profile k.succ (neutralCycle.mover k)) := by
  obtain ⟨hne, hupd⟩ := isUnilateralStep_iff_ne_and_eq_update.mp (neutralCycle.step k)
  exact ⟨hupd, hne, fun t => by simp [zeroGame]⟩

/-- Each step is a cost tie, and the payoff path integral around the cycle is zero. -/
theorem neutralCycle_ties (k : Fin 4) :
    zeroGame.cost (neutralCycle.mover k) (neutralCycle.profile k.succ) =
      zeroGame.cost (neutralCycle.mover k) (neutralCycle.profile k.castSucc) ∧
      neutralCycle.pathIntegral zeroGame = 0 :=
  ⟨by simp only [zeroGame_cost], by simp [UnilateralPath.pathIntegral, zeroGame]⟩

/-- Lookup for the four positions of one period, indexed from `0` to `3`. -/
def cycleAt : ℕ → ∀ _ : Fin 2, Fin 2
  | 0 => prof 0 0
  | 1 => prof 1 0
  | 2 => prof 1 1
  | _ => prof 0 1

/-- The profile after `n` steps of periodic play, obtained by reducing `n` modulo four. -/
def neutralPlay (n : ℕ) : ∀ _ : Fin 2, Fin 2 := cycleAt (n % 4)

/-- The mover at step `n`: the players alternate. -/
def neutralMover (n : ℕ) : Fin 2 := if n % 2 = 0 then 0 else 1

/-- Periodic play agrees with the cycle on its first five positions. -/
theorem neutralPlay_eq_profile : ∀ k : Fin 5, neutralPlay k = neutralCycle.profile k := by
  decide

theorem neutralPlay_add_four (n : ℕ) : neutralPlay (n + 4) = neutralPlay n := by
  simp [neutralPlay]

/-- Every step of periodic play is a unilateral change of the alternating mover's action. -/
theorem neutralPlay_step (n : ℕ) :
    IsUnilateralStep (neutralMover n) (neutralPlay n) (neutralPlay (n + 1)) := by
  unfold IsUnilateralStep neutralPlay neutralMover
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h
  · rw [h, show (n + 1) % 4 = 1 by omega, show n % 2 = 0 by omega]; decide
  · rw [h, show (n + 1) % 4 = 2 by omega, show n % 2 = 1 by omega]; decide
  · rw [h, show (n + 1) % 4 = 3 by omega, show n % 2 = 0 by omega]; decide
  · rw [h, show (n + 1) % 4 = 0 by omega, show n % 2 = 1 by omega]; decide

/-- Periodic play is never stationary. -/
theorem neutralPlay_ne_succ (n : ℕ) : neutralPlay (n + 1) ≠ neutralPlay n := fun h =>
  (neutralPlay_step n).1 (congrFun h _)

/-- The movers of periodic play alternate. -/
theorem neutralMover_succ_ne (n : ℕ) : neutralMover (n + 1) ≠ neutralMover n := by
  unfold neutralMover
  split_ifs <;> first | decide | (exfalso; omega)

/-- Every step of periodic play is a best response of the mover. -/
theorem neutralPlay_isBestResponse (n : ℕ) :
    zeroGame.IsBestResponse (neutralMover n) (neutralPlay n)
      (neutralPlay (n + 1) (neutralMover n)) := fun t => by
  simp [zeroGame]

/-- A change of one player's action to a best response. -/
def BestResponseChange (t s : ∀ _ : Fin 2, Fin 2) : Prop :=
  ∃ i, IsUnilateralStep i s t ∧ zeroGame.IsBestResponse i s (t i)

/-- Unlike strict improvement, best-response change in the zero game is not well-founded. -/
theorem not_wellFounded_bestResponseChange : ¬ WellFounded BestResponseChange := by
  intro hwf
  obtain ⟨_, ⟨n, rfl⟩, hmin⟩ := hwf.has_min (Set.range neutralPlay) ⟨_, 0, rfl⟩
  exact hmin _ ⟨n + 1, rfl⟩ ⟨neutralMover n, neutralPlay_step n, neutralPlay_isBestResponse n⟩

/-! ## Week 13: an actual congestion game -/

/-- Player `0` (A) uses resource `0` or resource `1`; player `1` (B) uses resource `1` or both.
The delays are `3n - 1` on resource `0` and `3n - 2` on resource `1`. -/
noncomputable def congestion : PotentialGame.CongestionGame (Fin 2) (Fin 2) (fun _ => Fin 2) where
  uses i a := if i = 0 then (if a = 0 then {0} else {1}) else (if a = 0 then {1} else {0, 1})
  delay e n := if e = 0 then 3 * n - 1 else 3 * n - 2

/-- The delays of the exercise: `c₁(1) = 2, c₁(2) = 5, c₂(1) = 1, c₂(2) = 4`. -/
theorem delay_table :
    congestion.delay 0 1 = 2 ∧ congestion.delay 0 2 = 5 ∧
      congestion.delay 1 1 = 1 ∧ congestion.delay 1 2 = 4 := by
  norm_num [congestion]

theorem uses_A0 : congestion.uses 0 0 = {0} := rfl
theorem uses_A1 : congestion.uses 0 1 = {1} := rfl
theorem uses_B0 : congestion.uses 1 0 = {1} := rfl
theorem uses_B1 : congestion.uses 1 1 = {0, 1} := rfl

theorem load_00 : congestion.load (prof 0 0) 0 = 1 ∧ congestion.load (prof 0 0) 1 = 1 := by
  decide
theorem load_01 : congestion.load (prof 0 1) 0 = 2 ∧ congestion.load (prof 0 1) 1 = 1 := by
  decide
theorem load_10 : congestion.load (prof 1 0) 0 = 0 ∧ congestion.load (prof 1 0) 1 = 2 := by
  decide
theorem load_11 : congestion.load (prof 1 1) 0 = 1 ∧ congestion.load (prof 1 1) 1 = 2 := by
  decide

/-- The costs `(A, B)` at the four profiles: `(2,1), (5,6), (4,4), (4,6)`. -/
theorem cost_table :
    (congestion.cost 0 (prof 0 0) = 2 ∧ congestion.cost 1 (prof 0 0) = 1) ∧
      (congestion.cost 0 (prof 0 1) = 5 ∧ congestion.cost 1 (prof 0 1) = 6) ∧
      (congestion.cost 0 (prof 1 0) = 4 ∧ congestion.cost 1 (prof 1 0) = 4) ∧
      (congestion.cost 0 (prof 1 1) = 4 ∧ congestion.cost 1 (prof 1 1) = 6) := by
  simp only [PotentialGame.CongestionGame.cost, prof_zero, prof_one, uses_A0, uses_A1, uses_B0,
    uses_B1, Finset.sum_singleton,
    Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide), load_00, load_01, load_10, load_11]
  norm_num [congestion]

/-- Rosenthal's potential at the four profiles: `3, 8, 5, 7`. -/
theorem potential_table :
    congestion.potential (prof 0 0) = 3 ∧ congestion.potential (prof 0 1) = 8 ∧
      congestion.potential (prof 1 0) = 5 ∧ congestion.potential (prof 1 1) = 7 := by
  simp only [PotentialGame.CongestionGame.potential, Fin.sum_univ_two, load_00, load_01, load_10,
    load_11, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [congestion]

/-- Rosenthal's theorem for this instance. -/
theorem congestion_isExactPotential :
    PotentialGame.IsExactPotential congestion.cost congestion.potential :=
  congestion.isExactPotential_potential

/-- From potential `7`, B moves to `{2}` (cost `6 → 4`). -/
theorem improvingMove_B : PotentialGame.ImprovingMove congestion.cost (prof 1 0) (prof 1 1) :=
  ⟨1, 0, (update_prof_one 1 1 0).symm, by
    rw [cost_table.2.2.1.2, cost_table.2.2.2.2]; norm_num⟩

/-- From potential `5`, A moves to `{1}` (cost `4 → 2`). -/
theorem improvingMove_A : PotentialGame.ImprovingMove congestion.cost (prof 0 0) (prof 1 0) :=
  ⟨0, 0, (update_prof_zero 1 0 0).symm, by
    rw [cost_table.1.1, cost_table.2.2.1.1]; norm_num⟩

/-- Along the strict path the potential falls, by the general theorem, and the values are
`7 → 5 → 3`. -/
theorem potential_strictPath :
    congestion.potential (prof 1 0) < congestion.potential (prof 1 1) ∧
      congestion.potential (prof 0 0) < congestion.potential (prof 1 0) ∧
      (congestion.potential (prof 1 1), congestion.potential (prof 1 0),
        congestion.potential (prof 0 0)) = (7, 5, 3) := by
  refine ⟨congestion_isExactPotential.lt_of_improvingMove improvingMove_B,
    congestion_isExactPotential.lt_of_improvingMove improvingMove_A, ?_⟩
  obtain ⟨h₀, -, h₂, h₃⟩ := potential_table
  rw [h₀, h₂, h₃]

/-- The endpoint `({1}, {2})` minimises the potential. -/
theorem potential_min (t : ∀ _ : Fin 2, Fin 2) :
    congestion.potential (prof 0 0) ≤ congestion.potential t := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := potential_table
  rcases profile_cases t with rfl | rfl | rfl | rfl <;> linarith

/-- The endpoint is a pure Nash equilibrium, as a potential minimiser. -/
theorem isPureNash_endpoint : PotentialGame.IsPureNash congestion.cost (prof 0 0) :=
  congestion_isExactPotential.isPureNash_of_forall_le potential_min

/-- The endpoint is the unique pure Nash equilibrium. -/
theorem isPureNash_iff (s : ∀ _ : Fin 2, Fin 2) :
    PotentialGame.IsPureNash congestion.cost s ↔ s = prof 0 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ isPureNash_endpoint⟩
  obtain ⟨⟨-, -⟩, ⟨h01A, -⟩, ⟨h10A, -⟩, ⟨h11A, h11B⟩⟩ := cost_table
  have h00A := cost_table.1.1
  have h01B := cost_table.2.1.2
  have h10B := cost_table.2.2.1.2
  rcases profile_cases s with rfl | rfl | rfl | rfl
  · rfl
  · have := h 0 1
    rw [update_prof_zero] at this
    linarith
  · have := h 0 0
    rw [update_prof_zero] at this
    linarith
  · have := h 1 0
    rw [update_prof_one] at this
    linarith

/-- The strict path `7 → 5 → 3` as a list. -/
def strictPath : List (∀ _ : Fin 2, Fin 2) := [prof 1 1, prof 1 0, prof 0 0]

theorem isStrictBetterResponse_of_improvingMove {s t : ∀ _ : Fin 2, Fin 2}
    (h : PotentialGame.ImprovingMove congestion.cost t s) :
    IsStrictBetterResponse congestion.cost s t := h

/-- The strict path is a maximal improvement path. -/
theorem strictPath_isMaximal : IsMaximalImprovementPath congestion.cost strictPath :=
  isMaximalImprovementPath_of_last (by simp [strictPath])
    (.cons_cons (isStrictBetterResponse_of_improvingMove improvingMove_B)
      (.cons_cons (isStrictBetterResponse_of_improvingMove improvingMove_A) (.singleton _)))
    rfl (PotentialGame.isPureNash_iff_root.mp isPureNash_endpoint)

/-- Every maximal improvement path, from any start, ends at the unique equilibrium
(`maximal_improvement_path_last_is_nash`). -/
theorem getLast_eq_of_isMaximalImprovementPath {path : List (∀ _ : Fin 2, Fin 2)}
    (h : IsMaximalImprovementPath congestion.cost path) : path.getLast h.1 = prof 0 0 :=
  (isPureNash_iff _).mp (PotentialGame.isPureNash_iff_root.mpr
    (maximal_improvement_path_last_is_nash h))

theorem strictPath_getLast : strictPath.getLast strictPath_isMaximal.1 = prof 0 0 :=
  getLast_eq_of_isMaximalImprovementPath strictPath_isMaximal

/-- From `({1}, {1,2})`, B moves to `{2}` (cost `6 → 1`). -/
theorem improvingMove_B' : PotentialGame.ImprovingMove congestion.cost (prof 0 0) (prof 0 1) :=
  ⟨1, 0, (update_prof_one 0 1 0).symm, by
    rw [cost_table.1.2, cost_table.2.1.2]; norm_num⟩

/-- A maximal improvement path starts at every profile. -/
theorem exists_isMaximalImprovementPath (s : ∀ _ : Fin 2, Fin 2) :
    ∃ path, path.head? = some s ∧ IsMaximalImprovementPath congestion.cost path := by
  have hNE := PotentialGame.isPureNash_iff_root.mp isPureNash_endpoint
  have hB := isStrictBetterResponse_of_improvingMove improvingMove_B
  have hA := isStrictBetterResponse_of_improvingMove improvingMove_A
  have hB' := isStrictBetterResponse_of_improvingMove improvingMove_B'
  rcases profile_cases s with rfl | rfl | rfl | rfl
  · exact ⟨[prof 0 0], rfl, isMaximalImprovementPath_of_last (by simp) (.singleton _) rfl hNE⟩
  · exact ⟨[prof 0 1, prof 0 0], rfl,
      isMaximalImprovementPath_of_last (by simp) (.cons_cons hB' (.singleton _)) rfl hNE⟩
  · exact ⟨[prof 1 0, prof 0 0], rfl,
      isMaximalImprovementPath_of_last (by simp) (.cons_cons hA (.singleton _)) rfl hNE⟩
  · exact ⟨strictPath, rfl, strictPath_isMaximal⟩

/-- An unrestricted unilateral move need not improve: from potential `7`, A's move to `{1}`
raises A's cost `4 → 5` and the potential `7 → 8` by the same amount. -/
theorem unrestricted_move_raises_potential :
    ¬ PotentialGame.ImprovingMove congestion.cost (Function.update (prof 1 1) 0 0) (prof 1 1) ∧
      congestion.potential (prof 1 1) < congestion.potential (Function.update (prof 1 1) 0 0) ∧
      congestion.cost 0 (Function.update (prof 1 1) 0 0) - congestion.cost 0 (prof 1 1) =
        congestion.potential (Function.update (prof 1 1) 0 0) -
          congestion.potential (prof 1 1) := by
  have hexact := congestion_isExactPotential (prof 1 1) 0 0
  rw [update_prof_zero] at hexact ⊢
  obtain ⟨-, h₁, -, h₃⟩ := potential_table
  refine ⟨fun ⟨i, a, hupd, hlt⟩ => ?_, by linarith, hexact⟩
  rcases fin_two_cases i with rfl | rfl
  · rw [← update_prof_zero 1 1 0] at hupd hlt
    have ha : a = 0 := by
      have := congrFun hupd 0
      simpa using this.symm
    subst ha
    rw [update_prof_zero, cost_table.2.1.1, cost_table.2.2.2.1] at hlt
    norm_num at hlt
  · have := congrFun hupd 0
    simp at this

/-! ## Local versus global: a coordination game -/

/-- The common payoff: `2` at `(0,0)`, `1` at `(1,1)`, `0` off the diagonal. -/
noncomputable def coordPayoff (s : ∀ _ : Fin 2, Fin 2) : ℝ :=
  if s 0 = 0 ∧ s 1 = 0 then 2 else if s 0 = 1 ∧ s 1 = 1 then 1 else 0

/-- The common-payoff coordination game. -/
noncomputable def coordination : StrategicGame (Fin 2) (fun _ => Fin 2) where
  payoff _ s := coordPayoff s
  strategy_nonempty _ := inferInstance

@[simp] theorem coordination_payoff (i : Fin 2) (s : ∀ _ : Fin 2, Fin 2) :
    coordination.payoff i s = coordPayoff s := rfl

/-- Minus the common payoff. -/
noncomputable def coordPotential (s : ∀ _ : Fin 2, Fin 2) : ℝ := -coordPayoff s

theorem coordPayoff_table :
    coordPayoff (prof 0 0) = 2 ∧ coordPayoff (prof 0 1) = 0 ∧ coordPayoff (prof 1 0) = 0 ∧
      coordPayoff (prof 1 1) = 1 := by
  norm_num [coordPayoff]

theorem coordination_isExactPotential :
    PotentialGame.IsExactPotential coordination.cost coordPotential := by
  rw [PotentialGame.isExactPotential_cost_iff]
  intro σ i t
  change coordPayoff _ - coordPayoff _ = -coordPayoff _ - -coordPayoff _
  ring

/-- `(1,1)` is a Nash equilibrium. -/
theorem coord_isNash_11 : coordination.IsNash (prof 1 1) := by
  rw [StrategicGame.isNash_iff_update_le]
  obtain ⟨h₀, h₁, h₂, h₃⟩ := coordPayoff_table
  intro i t
  simp only [coordination_payoff]
  rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases t with rfl | rfl <;>
    simp only [update_prof_zero, update_prof_one] <;> linarith

/-- The improvement path `(1,0) → (1,1)`: player `1` coordinates on action `1`. -/
noncomputable def coordPath : List (∀ _ : Fin 2, Fin 2) := [prof 1 0, prof 1 1]

theorem coordPath_isMaximal : IsMaximalImprovementPath coordination.cost coordPath := by
  obtain ⟨-, -, h₂, h₃⟩ := coordPayoff_table
  have hstep : IsStrictBetterResponse coordination.cost (prof 1 0) (prof 1 1) := by
    refine ⟨1, 1, (update_prof_one 1 0 1).symm, ?_⟩
    simp only [StrategicGame.cost_eq]
    simp only [coordination_payoff]
    linarith
  exact isMaximalImprovementPath_of_last (by simp [coordPath]) (.cons_cons hstep (.singleton _))
    rfl ((StrategicGame.isNash_iff_isPureNash_cost coordination _).mp coord_isNash_11)

/-- The endpoint of the maximal path `coordPath` is a pure Nash equilibrium and a local minimum
of the potential, but not a global minimum: `(0,0)` has a lower potential. -/
theorem coord_local_not_global :
    coordPath.getLast coordPath_isMaximal.1 = prof 1 1 ∧
      IsPureNash coordination.cost (coordPath.getLast coordPath_isMaximal.1) ∧
      (∀ i a, coordPotential (prof 1 1) ≤ coordPotential (Function.update (prof 1 1) i a)) ∧
      ¬ ∀ t, coordPotential (prof 1 1) ≤ coordPotential t := by
  obtain ⟨h₀, -, -, h₃⟩ := coordPayoff_table
  have hNash := (PotentialGame.isPureNash_cost_iff_isNash coordination _).mpr coord_isNash_11
  refine ⟨rfl, maximal_improvement_path_last_is_nash coordPath_isMaximal, fun i a => ?_,
    fun h => ?_⟩
  · have := coordination_isExactPotential (prof 1 1) i a
    have := hNash i a
    linarith
  · have := h (prof 0 0)
    simp only [coordPotential] at this
    linarith

/-! ## Negative clients -/

/-- An exact potential of the zero game cannot distinguish `(1,1)` from `(0,0)`. -/
theorem zeroGame_no_nonconstant_potential :
    ¬ ∃ Φ, PotentialGame.IsExactPotential zeroGame.cost Φ ∧ Φ (prof 1 1) ≠ Φ (prof 0 0) :=
  fun ⟨_, hΦ, hne⟩ => hne (zeroGame_potential_eq hΦ _)

/-- The congestion game has no infinite strict improvement sequence (finite improvement
property, from Rosenthal's potential). -/
theorem congestion_wellFounded : WellFounded (PotentialGame.ImprovingMove congestion.cost) :=
  congestion.wellFounded_improvingMove

/-- No other profile of the congestion game is an equilibrium; in particular the starting
profile of the strict path, of potential `7`, is not. -/
theorem not_isPureNash_of_ne {s : ∀ _ : Fin 2, Fin 2} (hs : s ≠ prof 0 0) :
    ¬ PotentialGame.IsPureNash congestion.cost s :=
  fun h => hs ((isPureNash_iff s).mp h)

/-- The off-diagonal profile `(0,1)` of the coordination game is not an equilibrium. -/
theorem coord_not_isNash_01 : ¬ coordination.IsNash (prof 0 1) := by
  rw [StrategicGame.isNash_iff_update_le]
  obtain ⟨h₀, h₁, -, -⟩ := coordPayoff_table
  intro h
  have := h 1 0
  simp only [coordination_payoff, update_prof_one] at this
  linarith

end MathlibExtTest.GameTheory.CongestionAndNeutralMoves
