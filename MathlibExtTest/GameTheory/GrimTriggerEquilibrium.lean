/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.GrimTriggerEquilibrium
public import Mathlib.Tactic.NormNum

/-! Examples for `MathlibExt.GameTheory.GrimTriggerEquilibrium`.

In the `(5, 3, 1, 0)` prisoner's dilemma grim trigger is subgame perfect at `δ = 1/2` (the
threshold, attained) and at `δ = 3/4`, and is not at `δ = 0` or `δ = 1/4`. At `δ = 1/4` each
player gains from the full deviation "defect forever", computed from the actual play, without
the one-period principle. After a defection followed by mutual cooperation both players still
defect, for every length of the later cooperation. With temptation `4` instead of `5` the
threshold moves to `1/3`, attained, and fails at `1/4`. Always cooperating produces the same
play from the root as grim trigger but is not subgame perfect. -/

@[expose] public section

namespace MathlibExtTest.GameTheory.GrimTriggerEquilibrium

open MathlibExt.GameTheory MathlibExt.GameTheory.DiscountedRepeatedGame
open MathlibExt.GameTheory.EvolutionaryGame (symmetricGame)
open MathlibExt.GameTheory.RepeatedPrisonersDilemma MathlibExt.GameTheory.GrimTriggerEquilibrium

/-- Public histories of the prisoner's dilemma. -/
local notation "PDHistory" => History (fun _ : Fin 2 => Bool)

/-! ### The `(5, 3, 1, 0)` game: equality, above and below the threshold -/

/-- At the threshold `δ = 1/2` grim trigger is subgame perfect. -/
theorem spe_half : IsSubgamePerfect (symmetricGame Payoffs.classic.stage) (1 / 2) grim :=
  (grim_isSubgamePerfect_iff_half_le (by norm_num) (by norm_num)).2 le_rfl

/-- At `δ = 3/4` grim trigger is subgame perfect. -/
theorem spe_three_quarters : IsSubgamePerfect (symmetricGame Payoffs.classic.stage) (3 / 4) grim :=
  (grim_isSubgamePerfect_iff_half_le (by norm_num) (by norm_num)).2 (by norm_num)

/-- At `δ = 1/4` grim trigger is not subgame perfect. -/
theorem not_spe_quarter :
    ¬ IsSubgamePerfect (symmetricGame Payoffs.classic.stage) (1 / 4) grim := by
  rw [grim_isSubgamePerfect_iff_half_le (by norm_num) (by norm_num)]
  norm_num

/-- A myopic player (`δ = 0`) defects: grim trigger is not subgame perfect. -/
theorem not_spe_zero : ¬ IsSubgamePerfect (symmetricGame Payoffs.classic.stage) 0 grim := by
  rw [grim_isSubgamePerfect_iff_half_le le_rfl (by norm_num)]
  norm_num

/-- The cooperative one-period test at the root is `5 - 4δ ≤ 3`, for both players. -/
theorem oneShot_root_iff (i : Fin 2) {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ < 1) :
    ((1 - δ) * (symmetricGame Payoffs.classic.stage).payoff i (Function.update (grim []) i false) +
        δ * value (symmetricGame Payoffs.classic.stage) δ grim
          (Function.update (grim []) i false :: []) i ≤
        value (symmetricGame Payoffs.classic.stage) δ grim [] i) ↔ 5 - 4 * δ ≤ 3 := by
  rw [oneShot_grim_at_iff Payoffs.classic hδ h1]
  simp only [state_nil, GrimState.action, GrimState.next, GrimState.value, Payoffs.stage,
    Payoffs.classic]
  constructor <;> intro h <;> linarith

/-! ### An actual profitable deviation below the threshold, for both players -/

/-- Player `i` defects at every history; the opponent keeps playing grim trigger. -/
noncomputable def defectForever (i : Fin 2) : Policy (fun _ : Fin 2 => Bool) :=
  deviate grim i (fun _ => false)

/-- Where the state is punishment, defecting forever agrees with grim trigger. -/
theorem defectForever_of_punish (i : Fin 2) {h : PDHistory} (hp : state h = .punish) :
    defectForever i h = grim h := by
  funext j
  simp [defectForever, deviate, grim_apply, hp, GrimState.action, Function.update_apply]

/-- From a punishment history the two profiles generate the same play. -/
theorem historyAt_defectForever (i : Fin 2) {h : PDHistory} (hp : state h = .punish)
    (n : ℕ) : historyAt (defectForever i) h n = historyAt grim h n := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [historyAt, historyAt, defectForever_of_punish i hp]
    exact ih (by rw [state_grim_cons, hp])

/-- The root move of the deviation: `i` defects, the opponent cooperates. -/
theorem defectForever_nil (i : Fin 2) :
    defectForever i [] = Function.update (fun _ => true) i false :=
  rfl

theorem state_defectForever_nil (i : Fin 2) :
    state [defectForever i []] = .punish := by
  rw [defectForever_nil]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rfl
  · rfl

/-- The actual value of defecting forever from the root is `(1 - δ) 5 + δ 1`. -/
theorem value_defectForever (i : Fin 2) {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ < 1) :
    value (symmetricGame Payoffs.classic.stage) δ (defectForever i) [] i = (1 - δ) * 5 + δ * 1 := by
  rw [value_rec (symmetricGame Payoffs.classic.stage) hδ h1 _ _ i (abs_payoff_le Payoffs.classic i)]
  have hfirst : (symmetricGame Payoffs.classic.stage).payoff i (defectForever i []) = 5 := by
    rw [defectForever_nil]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rfl
    · rfl
  have hcont :
      value (symmetricGame Payoffs.classic.stage) δ (defectForever i)
        [defectForever i []] i = 1 := by
    apply value_eq_of_payoff_eq hδ h1
    intro n
    rw [historyAt_defectForever i (state_defectForever_nil i),
      defectForever_of_punish i (by rw [state_historyAt_grim, state_defectForever_nil]),
      payoff_grim_historyAt, state_defectForever_nil]
    rfl
  rw [hfirst, hcont]

/-- At `δ = 1/4` defecting forever gives either player `4 > 3`: a full contingent deviation
refutes subgame perfection directly, for both players. -/
theorem defectForever_profitable (i : Fin 2) :
    value (symmetricGame Payoffs.classic.stage) (1 / 4) grim [] i <
      value (symmetricGame Payoffs.classic.stage) (1 / 4) (defectForever i) [] i := by
  rw [value_grim Payoffs.classic (by norm_num) (by norm_num),
    value_defectForever i (by norm_num) (by norm_num)]
  norm_num [GrimState.value, Payoffs.classic]

theorem not_spe_quarter_by_deviation (i : Fin 2) :
    ¬ IsSubgamePerfect (symmetricGame Payoffs.classic.stage) (1 / 4) grim := fun hs =>
  absurd (hs [] i (fun _ => false)) (not_le.2 (defectForever_profitable i))

example : ¬ IsSubgamePerfect (symmetricGame Payoffs.classic.stage) (1 / 4) grim :=
  not_spe_quarter_by_deviation 0

example : ¬ IsSubgamePerfect (symmetricGame Payoffs.classic.stage) (1 / 4) grim :=
  not_spe_quarter_by_deviation 1

/-! ### Pristine and dirty histories -/

/-- `k` dates of mutual cooperation. -/
def cooperation (k : ℕ) : PDHistory :=
  List.replicate k (fun _ => true)

/-- Player `1` defected at the first date; two dates of mutual cooperation followed. -/
def dirtyHistory : PDHistory :=
  [fun _ => true, fun _ => true, ![true, false]]

theorem state_cooperation (k : ℕ) : state (cooperation k) = .coop := by
  rw [state_eq_coop_iff]
  intro b hb
  unfold cooperation at hb
  rw [List.eq_of_mem_replicate hb]
  exact ⟨rfl, rfl⟩

/-- Both players cooperate after any number of dates of mutual cooperation. -/
theorem grim_cooperation (k : ℕ) (i : Fin 2) : grim (cooperation k) i = true := by
  rw [grim_apply, state_cooperation]
  rfl

theorem state_dirtyHistory : state dirtyHistory = .punish := rfl

/-- After the dirty history, and after any further dates of mutual cooperation, both players
defect. -/
theorem grim_after_dirty (k : ℕ) (i : Fin 2) :
    grim (cooperation k ++ dirtyHistory) i = false := by
  rw [grim_apply, state_append_of_eq_punish _ state_dirtyHistory]
  rfl

example : grim dirtyHistory 0 = false ∧ grim dirtyHistory 1 = false :=
  ⟨grim_after_dirty 0 0, grim_after_dirty 0 1⟩

/-- The dirty history is not pristine although its last two dates are cooperative. -/
theorem dirtyHistory_not_pristine :
    ¬ ∀ b ∈ dirtyHistory, b 0 = true ∧ b 1 = true := by
  rw [← state_eq_coop_iff, state_dirtyHistory]
  decide

/-- The actual continuation value after the dirty history is the punishment payoff `1`. -/
theorem value_after_dirty (k : ℕ) (i : Fin 2) {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ < 1) :
    value (symmetricGame Payoffs.classic.stage) δ grim (cooperation k ++ dirtyHistory) i = 1 := by
  rw [value_grim Payoffs.classic hδ h1, state_append_of_eq_punish _ state_dirtyHistory]
  rfl

/-- On the path from the root both players receive the reward `3`. -/
theorem value_root (i : Fin 2) {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ < 1) :
    value (symmetricGame Payoffs.classic.stage) δ grim [] i = 3 := by
  rw [value_grim Payoffs.classic hδ h1, state_nil]
  rfl

/-! ### A changed payoff moves the threshold -/

/-- The prisoner's dilemma with temptation `4`: `(T, R, P, S) = (4, 3, 1, 0)`. -/
def lowTemptation : Payoffs :=
  ⟨4, 3, 1, 0⟩

theorem lowTemptation_spe_iff {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ < 1) :
    IsSubgamePerfect (symmetricGame lowTemptation.stage) δ grim ↔ 1 / 3 ≤ δ := by
  rw [grim_isSubgamePerfect_iff lowTemptation (by norm_num [lowTemptation]) hδ h1]
  simp only [lowTemptation]
  constructor <;> intro h <;> linarith

/-- At the new threshold `δ = 1/3` grim trigger is subgame perfect. -/
theorem lowTemptation_spe_third :
    IsSubgamePerfect (symmetricGame lowTemptation.stage) (1 / 3) grim :=
  (lowTemptation_spe_iff (by norm_num) (by norm_num)).2 le_rfl

/-- Below it, at `δ = 1/4`, it is not. -/
theorem lowTemptation_not_spe_quarter :
    ¬ IsSubgamePerfect (symmetricGame lowTemptation.stage) (1 / 4) grim := by
  rw [lowTemptation_spe_iff (by norm_num) (by norm_num)]
  norm_num

/-- At `δ = 2/5` grim trigger is subgame perfect with temptation `4` but not with `5`. -/
example : IsSubgamePerfect (symmetricGame lowTemptation.stage) (2 / 5) grim ∧
    ¬ IsSubgamePerfect (symmetricGame Payoffs.classic.stage) (2 / 5) grim := by
  rw [lowTemptation_spe_iff (by norm_num) (by norm_num),
    grim_isSubgamePerfect_iff_half_le (by norm_num) (by norm_num)]
  norm_num

/-! ### Profile versus outcome -/

/-- Both players cooperate at every history. -/
def alwaysCooperate : Policy (fun _ : Fin 2 => Bool) := fun _ _ => true

/-- From the root, always cooperating and grim trigger generate the same play. -/
theorem historyAt_alwaysCooperate (n : ℕ) :
    historyAt alwaysCooperate [] n = historyAt grim [] n := by
  suffices ∀ k : ℕ, ∀ n, historyAt alwaysCooperate (cooperation k) n =
      historyAt grim (cooperation k) n from this 0 n
  intro k n
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have hg : grim (cooperation k) = alwaysCooperate (cooperation k) := by
      funext i
      exact grim_cooperation k i
    have hc : grim (cooperation k) :: cooperation k = cooperation (k + 1) := by
      rw [hg]
      rfl
    rw [historyAt, historyAt, ← hg, hc]
    exact ih (k + 1)

/-- Always cooperating fails the one-period test at `δ = 1/2` (it gives no incentive to stop a
defection), so it is not subgame perfect although its outcome equals that of grim trigger. -/
theorem not_spe_alwaysCooperate :
    ¬ IsSubgamePerfect (symmetricGame Payoffs.classic.stage) (1 / 2) alwaysCooperate := by
  intro hs
  have h := IsSubgamePerfect.oneShot (by norm_num) (by norm_num)
    (abs_payoff_le Payoffs.classic) hs [] 0 false
  have hv : ∀ h' : PDHistory,
      value (symmetricGame Payoffs.classic.stage) (1 / 2) alwaysCooperate h' 0 = 3 := fun h' =>
    value_eq_of_payoff_eq (by norm_num) (by norm_num) fun _ => rfl
  simp only [hv] at h
  have hp : (symmetricGame Payoffs.classic.stage).payoff 0
      (Function.update (alwaysCooperate []) 0 false) = 5 := rfl
  rw [hp] at h
  norm_num at h

end MathlibExtTest.GameTheory.GrimTriggerEquilibrium
