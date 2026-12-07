/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GameTheory.OrdinalPotentialCycles

/-!
# Tests for ordinal potentials, weak improvement cycles and the finite improvement property

Two-player games with Boolean strategies. Player `false` picks `s false`, player `true`
picks `s true`. `prof x y` is the profile where player `false` plays `x` and player `true`
plays `y`.
-/

namespace MathlibExtTest.GameTheory.OrdinalPotentialCycles

open MathlibExt.GameTheory.PotentialGame Relation

/-- The profile where player `false` plays `x` and player `true` plays `y`. -/
def prof (x y : Bool) : Bool → Bool := fun b => if b then y else x

theorem update_false (x y z : Bool) :
    Function.update (prof x y) false z = prof z y := by
  funext b; cases b <;> rfl

theorem update_true (x y z : Bool) :
    Function.update (prof x y) true z = prof x z := by
  funext b; cases b <;> rfl

/-! ## A tie cycle: finite improvement property but no ordinal potential

Player `false` pays `1` at `prof false false` and `0` elsewhere; player `true` always pays `0`.
The only improving move is from `prof false false` to `prof true false`, so improvement paths are
finite, yet three tie moves close a loop through that strict improvement. -/

def tieCostN : Bool → (Bool → Bool) → ℕ
  | false, s => if s false = false ∧ s true = false then 1 else 0
  | true, _ => 0

noncomputable def tieCost (i : Bool) (s : Bool → Bool) : ℝ := (tieCostN i s : ℝ)

theorem tieCost_le {i : Bool} {t s : Bool → Bool} (h : tieCostN i t ≤ tieCostN i s) :
    tieCost i t ≤ tieCost i s := by
  unfold tieCost; exact_mod_cast h

theorem tieCost_lt {i : Bool} {t s : Bool → Bool} (h : tieCostN i t < tieCostN i s) :
    tieCost i t < tieCost i s := by
  unfold tieCost; exact_mod_cast h

theorem tie_strictlyBelow_self :
    StrictlyBelowByMoves tieCost (prof false false) (prof false false) := by
  refine ⟨prof true false, prof false false, ?_, ?_, ReflTransGen.refl⟩
  · -- tie moves: `prof true false` → `prof true true` → `prof false true` → `prof false false`
    refine ReflTransGen.head ⟨true, false, (update_true false true false).symm,
      tieCost_le (by decide)⟩ ?_
    refine ReflTransGen.head ⟨false, false, (update_false true true false).symm,
      tieCost_le (by decide)⟩ ?_
    exact ReflTransGen.single ⟨true, true, (update_true true false true).symm,
      tieCost_le (by decide)⟩
  · exact ⟨false, true, (update_false false false true).symm, tieCost_lt (by decide)⟩

theorem tie_has_weak_cycle : ¬ HasNoWeakImprovementCycle tieCost :=
  fun h => h _ tie_strictlyBelow_self

theorem tie_no_ordinalPotential :
    ¬ ∃ Φ : (Bool → Bool) → ℝ, IsOrdinalPotential tieCost Φ :=
  fun h => tie_has_weak_cycle (exists_isOrdinalPotential_iff_hasNoWeakImprovementCycle.1 h)

/-- Player `false`'s cost is a generalized ordinal potential for the tie game. -/
theorem tie_generalizedOrdinal : IsGeneralizedOrdinalPotential tieCost (tieCost false) := by
  rintro t s ⟨i, a, rfl, hlt⟩
  cases i
  · exact hlt
  · exact absurd hlt (by simp [tieCost, tieCostN])

theorem tie_hasFIP : HasFIP tieCost :=
  exists_isGeneralizedOrdinalPotential_iff_hasFIP.1 ⟨_, tie_generalizedOrdinal⟩

/-- The tie game separates the two notions. -/
example : HasFIP tieCost ∧ ¬ ∃ Φ : (Bool → Bool) → ℝ, IsOrdinalPotential tieCost Φ :=
  ⟨tie_hasFIP, tie_no_ordinalPotential⟩

/-- The canonical potential constructed from FIP decreases on every strict improvement in
this game, but cannot preserve all ties: this same function is generalized ordinal, not ordinal. -/
example : IsGeneralizedOrdinalPotential tieCost (improvementReachPotential tieCost) ∧
    ¬ IsOrdinalPotential tieCost (improvementReachPotential tieCost) :=
  ⟨isGeneralizedOrdinalPotential_improvementReachPotential tie_hasFIP,
   fun h => tie_no_ordinalPotential ⟨_, h⟩⟩

/-- From the costly profile, a pure Nash equilibrium is reachable by improvements. -/
example : ∃ t, ReflTransGen (ImprovingMove tieCost) t (prof false false) ∧
    IsPureNash tieCost t :=
  exists_reflTransGen_isPureNash_of_hasFIP tie_hasFIP _

/-! ## Coordination: an ordinal potential exists

Both players pay `0` when their strategies match and `1` otherwise. -/

def coordCostN (_ : Bool) (s : Bool → Bool) : ℕ := if s false = s true then 0 else 1

noncomputable def coordCost (i : Bool) (s : Bool → Bool) : ℝ := (coordCostN i s : ℝ)

theorem coord_ordinal : IsOrdinalPotential coordCost (coordCost false) :=
  fun _ _ _ => Iff.rfl

theorem coord_noWeakCycle : HasNoWeakImprovementCycle coordCost :=
  exists_isOrdinalPotential_iff_hasNoWeakImprovementCycle.1 ⟨_, coord_ordinal⟩

example : HasFIP coordCost := hasFIP_of_isOrdinalPotential coord_ordinal

example : ∃ t, IsPureNash coordCost t := exists_isPureNash_of_isOrdinalPotential coord_ordinal

/-- The constructed count potential is a genuine ordinal potential for coordination. -/
example : IsOrdinalPotential coordCost (strictLowerPotential coordCost) :=
  isOrdinalPotential_strictLowerPotential coord_noWeakCycle

/-! ## A tie between distinct profiles

Player `false` is indifferent: it pays `0` everywhere. Player `true` pays `0` for playing `true`
and `1` for playing `false`, so player `true`'s cost is an ordinal potential. Player `false`
switching from `false` to `true` against `true` is a tie between the distinct profiles
`prof false true` and `prof true true`. The constructed count potential agrees on them but drops
strictly along player `true`'s improvement. -/

def indiffCostN : Bool → (Bool → Bool) → ℕ
  | false, _ => 0
  | true, s => if s true = true then 0 else 1

noncomputable def indiffCost (i : Bool) (s : Bool → Bool) : ℝ := (indiffCostN i s : ℝ)

theorem indiff_ordinal : IsOrdinalPotential indiffCost (indiffCost true) := by
  intro s i a
  cases i
  · simp [indiffCost, indiffCostN]
  · exact Iff.rfl

theorem indiff_noWeakCycle : HasNoWeakImprovementCycle indiffCost :=
  exists_isOrdinalPotential_iff_hasNoWeakImprovementCycle.1 ⟨_, indiff_ordinal⟩

/-- The tied move joins two distinct profiles. -/
theorem indiff_tie_distinct :
    Function.update (prof false true) false true = prof true true ∧
      prof true true ≠ prof false true :=
  ⟨update_false false true true, fun h => absurd (congrFun h false) (by decide)⟩

/-- The canonical count potential is equal across the tie between distinct profiles. -/
example : strictLowerPotential indiffCost (prof true true) =
    strictLowerPotential indiffCost (prof false true) := by
  have h := (isOrdinalPotential_strictLowerPotential indiff_noWeakCycle).eq_of_cost_eq
    (prof false true) false true rfl
  rwa [update_false] at h

/-- The count potential is not constant: it drops along player `true`'s improvement. -/
example : strictLowerPotential indiffCost (prof false true) <
    strictLowerPotential indiffCost (prof false false) :=
  (isOrdinalPotential_strictLowerPotential indiff_noWeakCycle).lt_of_improvingMove
    ⟨true, true, (update_true false false true).symm, by norm_num [indiffCost, indiffCostN, prof]⟩

/-! ## An all-tie game

With constant costs every move is a tie. Two opposite moves of player `false` form a closed path
of nonworsening moves through the distinct profiles `prof false false` and `prof true false`.
No strict improvement exists to insert into it, so the game has no weak improvement cycle, and
the count potential is zero everywhere. -/

noncomputable def constCost (_ : Bool) (_ : Bool → Bool) : ℝ := 0

theorem const_not_improvingMove (t s : Bool → Bool) : ¬ ImprovingMove constCost t s := by
  rintro ⟨i, a, -, h⟩
  exact lt_irrefl _ h

/-- A closed path of two opposite nonworsening moves through distinct profiles. -/
theorem const_closed_weak_path :
    ReflTransGen (NonworseningMove constCost) (prof false false) (prof false false) ∧
      NonworseningMove constCost (prof false false) (prof true false) ∧
      NonworseningMove constCost (prof true false) (prof false false) ∧
      prof true false ≠ prof false false := by
  have h₁ : NonworseningMove constCost (prof false false) (prof true false) :=
    ⟨false, false, (update_false true false false).symm, le_rfl⟩
  have h₂ : NonworseningMove constCost (prof true false) (prof false false) :=
    ⟨false, true, (update_false false false true).symm, le_rfl⟩
  exact ⟨ReflTransGen.head h₁ (ReflTransGen.single h₂), h₁, h₂,
    fun h => absurd (congrFun h false) (by decide)⟩

theorem const_noWeakCycle : HasNoWeakImprovementCycle constCost :=
  fun _ ⟨_, _, _, h, _⟩ => const_not_improvingMove _ _ h

/-- The count potential of the all-tie game is zero everywhere. -/
theorem const_strictLowerPotential (s : Bool → Bool) : strictLowerPotential constCost s = 0 := by
  have h : {t | StrictlyBelowByMoves constCost t s} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun _ ⟨_, _, _, h, _⟩ => const_not_improvingMove _ _ h
  simp [strictLowerPotential, strictLowerCount, h]

example : IsOrdinalPotential constCost (strictLowerPotential constCost) :=
  isOrdinalPotential_strictLowerPotential const_noWeakCycle

/-- Equal canonical potential across the tie between distinct profiles, from the general
theorem. -/
example : strictLowerPotential constCost (prof true false) =
    strictLowerPotential constCost (prof false false) := by
  have h := (isOrdinalPotential_strictLowerPotential const_noWeakCycle).eq_of_cost_eq
    (prof false false) false true rfl
  rwa [update_false] at h

/-! ## Matching pennies: no generalized ordinal potential

Player `false` wants to match, player `true` wants to mismatch; strict improvements cycle. -/

def penniesCostN : Bool → (Bool → Bool) → ℕ
  | false, s => if s false = s true then 0 else 1
  | true, s => if s false = s true then 1 else 0

noncomputable def penniesCost (i : Bool) (s : Bool → Bool) : ℝ := (penniesCostN i s : ℝ)

theorem penniesCost_lt {i : Bool} {t s : Bool → Bool} (h : penniesCostN i t < penniesCostN i s) :
    penniesCost i t < penniesCost i s := by
  unfold penniesCost; exact_mod_cast h

theorem pennies_cycle :
    TransGen (ImprovingMove penniesCost) (prof false false) (prof false false) := by
  -- `prof false false` → `prof false true` → `prof true true` → `prof true false` → back
  refine TransGen.head ⟨false, false, (update_false true false false).symm,
    penniesCost_lt (by decide)⟩ ?_
  refine TransGen.head ⟨true, false, (update_true true true false).symm,
    penniesCost_lt (by decide)⟩ ?_
  refine TransGen.head ⟨false, true, (update_false false true true).symm,
    penniesCost_lt (by decide)⟩ ?_
  exact TransGen.single ⟨true, true, (update_true false false true).symm,
    penniesCost_lt (by decide)⟩

theorem pennies_not_hasFIP : ¬ HasFIP penniesCost := not_hasFIP_of_improvementCycle pennies_cycle

example : ¬ ∃ Φ : (Bool → Bool) → ℝ, IsGeneralizedOrdinalPotential penniesCost Φ :=
  fun h => pennies_not_hasFIP (exists_isGeneralizedOrdinalPotential_iff_hasFIP.1 h)

example : ¬ ∃ Φ : (Bool → Bool) → ℝ, IsOrdinalPotential penniesCost Φ :=
  fun ⟨_, hΦ⟩ => pennies_not_hasFIP (hasFIP_of_isOrdinalPotential hΦ)

/-! ## The canonical Nash predicate and the relation forms -/

/-- In the tie game, `prof true false` is a pure Nash equilibrium in the canonical sense
`∀ i a, cost i s ≤ cost i (Function.update s i a)`. -/
example : IsPureNash tieCost (prof true false) := by
  intro i a
  cases i <;> cases a <;>
    simp only [update_false, update_true] <;> exact tieCost_le (by decide)

/-- The costly profile of the tie game is not a pure Nash equilibrium. -/
example : ¬ IsPureNash tieCost (prof false false) := by
  intro h
  have := h false true
  rw [update_false] at this
  exact absurd this (not_le.mpr (tieCost_lt (by decide)))

/-- The canonical predicate agrees with the absence of strictly improving moves. -/
example (s : Bool → Bool) :
    IsPureNash penniesCost s ↔ ∀ t, ¬ ImprovingMove penniesCost t s :=
  isPureNash_iff_forall_not_improvingMove s

/-- Matching pennies has no pure Nash equilibrium. -/
example (s : Bool → Bool) : ¬ IsPureNash penniesCost s := by
  intro h
  rw [isPureNash_iff_forall_not_improvingMove] at h
  have hs : s = prof (s false) (s true) := by funext b; cases b <;> rfl
  rw [hs] at h
  cases hf : s false <;> cases ht : s true <;> rw [hf, ht] at h
  · exact h _ ⟨true, true, (update_true false false true).symm, penniesCost_lt (by decide)⟩
  · exact h _ ⟨false, true, (update_false false true true).symm, penniesCost_lt (by decide)⟩
  · exact h _ ⟨false, false, (update_false true false false).symm, penniesCost_lt (by decide)⟩
  · exact h _ ⟨true, false, (update_true true true false).symm, penniesCost_lt (by decide)⟩

/-- The finite improvement property in relation form. -/
example : WellFounded (ImprovingMove tieCost) := hasFIP_iff_wellFounded.1 tie_hasFIP

example : ¬ WellFounded (ImprovingMove penniesCost) :=
  fun h => pennies_not_hasFIP (hasFIP_iff_wellFounded.2 h)

/-! ## Ordinal but not exact

Both players want to match; a mismatch costs player `false` one unit and player `true` two
units. The match indicator is an ordinal potential, but the cost changes around the square
`prof false false → prof true false → prof true true → prof false true → prof false false` sum
to `-2`, so there is no exact potential. -/

def asymCostN : Bool → (Bool → Bool) → ℕ
  | false, s => if s false = s true then 0 else 1
  | true, s => if s false = s true then 0 else 2

noncomputable def asymCost (i : Bool) (s : Bool → Bool) : ℝ := (asymCostN i s : ℝ)

theorem asym_ordinal : IsOrdinalPotential asymCost (coordCost false) := by
  intro s i a
  cases i
  · simp only [asymCost, coordCost, asymCostN, coordCostN]
  · simp only [asymCost, coordCost, asymCostN, coordCostN, Nat.cast_lt]
    split_ifs <;> decide

theorem asym_not_exact : ¬ ∃ Φ : (Bool → Bool) → ℝ, IsExactPotential asymCost Φ := by
  rintro ⟨Φ, hΦ⟩
  have h₁ := hΦ (prof false false) false true
  have h₂ := hΦ (prof true false) true true
  have h₃ := hΦ (prof true true) false false
  have h₄ := hΦ (prof false true) true false
  simp only [update_false, update_true] at h₁ h₂ h₃ h₄
  norm_num [asymCost, asymCostN, prof] at h₁ h₂ h₃ h₄
  linarith

example : HasNoWeakImprovementCycle asymCost :=
  exists_isOrdinalPotential_iff_hasNoWeakImprovementCycle.1 ⟨_, asym_ordinal⟩

end MathlibExtTest.GameTheory.OrdinalPotentialCycles
