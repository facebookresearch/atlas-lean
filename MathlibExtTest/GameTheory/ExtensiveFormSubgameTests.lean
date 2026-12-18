/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ExtensiveFormSubgame
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Occurrence and subgame-root regressions

* A cell repeated along one path: the whole game cuts no cell, yet its root is not a singleton
  entry, and the repeated occurrence is not a subgame root.
* A singleton entry whose subtree reaches a cell shared with a history outside it: singleton
  entry holds, the no-cut condition fails, so the entry is not a subgame root.
* Two terminal histories with equal payoffs are different occurrences.
* One shared binary cell allows two complete plans; two split binary cells allow four.
* A proper non-root occurrence that cuts no cell but is not a singleton entry is not a
  subgame root.
* Positive proper subgame roots: a perfect-information decision and a chance node. A decision
  after a hidden chance move whose cell spans both states is not a subgame root.
* Entry against fight: (Out, Fight) is a Nash equilibrium of the whole game but not subgame
  perfect, failing at the incumbent's proper subgame; (In, Accommodate) is subgame perfect.
-/

open MathlibExt.GameTheory ExtensiveFormGame

namespace ExtensiveFormSubgameTests

private abbrev Cells : Fin 2 → Type := fun _ => Bool
private abbrev Acts : ∀ i, Cells i → Type := fun _ _ => Bool
private abbrev Game := ExtensiveFormGame (Fin 2) Cells Acts

private def zeroLeaf : Game := .terminal fun _ => 0

/-! ## A cell repeated along one path -/

private def driverTail : Game := .decision 1 false fun _ => zeroLeaf

private def driverNext : Bool → Game
  | false => zeroLeaf
  | true => driverTail

private def driver : Game := .decision 1 false driverNext

private def driverRepeat : driver.Occurrence := some ⟨true, none⟩

private theorem driver_sameCell : driver.SameCell driver.root driverRepeat :=
  ⟨⟨1, false⟩, rfl, rfl⟩

-- The instance must synthesize for a variable tree, not only after reducing a particular tree.
example (t : Game) : Nonempty (Fintype t.Occurrence) := ⟨inferInstance⟩

-- The root and the later decision carry the same label but are distinct occurrences.
example : ¬ driver.IsPerfectInformation := by
  intro h
  have heq := h driver.root driverRepeat driver_sameCell
  cases heq

-- The tail on its own has just one decision occurrence, even though it has two terminal histories.
example : driverTail.IsPerfectInformation := by
  rintro (_ | ⟨a, ⟨⟩⟩) (_ | ⟨b, ⟨⟩⟩) ⟨x, hx, hy⟩
  · rfl
  · cases hy
  · cases hx
  · cases hx

-- The whole game cuts no cell and is a subgame.
example : driver.NoCellCut driver.root := driver.noCellCut_root
example : driver.IsSubgameRoot driver.root := driver.isSubgameRoot_root

-- Its root nevertheless shares its cell with a later occurrence on the same path.
example : ¬ driver.IsSingletonEntry driver.root := by
  intro h
  have h' := h driverRepeat driver_sameCell
  cases h'

-- The later occurrence cuts its cell, since the root is a cell-mate not below it.
example : ¬ driver.NoCellCut driverRepeat := by
  intro h
  obtain ⟨s, hs⟩ := h.isBelow_of_sameCell driver_sameCell.symm
  cases hs

example : ¬ driver.IsSubgameRoot driverRepeat := by
  rintro (h | ⟨h, -⟩)
  · cases h
  · have h' := h driver.root driver_sameCell.symm
    cases h'

-- The two terminal histories pay alike but are different occurrences.
private def stopLeaf : driver.Leaf := ⟨false, PUnit.unit⟩
private def lateLeaf : driver.Leaf := ⟨true, ⟨true, PUnit.unit⟩⟩

example : driver.leafPayoff stopLeaf = driver.leafPayoff lateLeaf := rfl

example : driver.leafOccurrence stopLeaf ≠ driver.leafOccurrence lateLeaf := fun h =>
  Bool.false_ne_true (congrArg Sigma.fst (driver.leafOccurrence_injective h))

example : driver.subtreeAt (driver.leafOccurrence lateLeaf) = .terminal fun _ => 0 :=
  driver.subtreeAt_leafOccurrence lateLeaf

/-! ## A singleton entry that cuts a cell -/

/-- Player 0 moves at cell `true` without knowing whether player 1 moved first. -/
private def late : Game := .decision 0 true fun _ => zeroLeaf

/-- Player 1's only decision. -/
private def probe : Game := .decision 1 false fun _ => late

private def cutNext : Bool → Game
  | false => probe
  | true => late

private def cutGame : Game := .decision 0 false cutNext

private def probeOcc : cutGame.Occurrence := some ⟨false, none⟩
private def lateBelow : cutGame.Occurrence := some ⟨false, some ⟨false, none⟩⟩
private def lateOutside : cutGame.Occurrence := some ⟨true, none⟩

private theorem probe_isSingletonEntry : cutGame.IsSingletonEntry probeOcc := by
  rintro o ⟨x, hx, hx'⟩
  obtain rfl : (⟨1, false⟩ : Σ i, Cells i) = x := Option.some.inj hx
  rcases o with _ | ⟨_ | _, o⟩
  · cases hx'
  · rcases o with _ | ⟨_ | _, o⟩
    · rfl
    · rcases o with _ | ⟨_ | _, ⟨⟩⟩ <;> cases hx'
    · rcases o with _ | ⟨_ | _, ⟨⟩⟩ <;> cases hx'
  · rcases o with _ | ⟨_ | _, ⟨⟩⟩ <;> cases hx'

private theorem late_sameCell : cutGame.SameCell lateBelow lateOutside :=
  ⟨⟨0, true⟩, rfl, rfl⟩

private theorem not_noCellCut_probe : ¬ cutGame.NoCellCut probeOcc := by
  intro h
  obtain ⟨s, hs⟩ := h lateBelow lateOutside ⟨some ⟨false, none⟩, rfl⟩ late_sameCell
  exact Bool.false_ne_true (congrArg Sigma.fst (Option.some.inj hs))

example : ¬ cutGame.IsSubgameRoot probeOcc := by
  rintro (h | ⟨-, h⟩)
  · cases h
  · exact not_noCellCut_probe h

/-! ## Counting complete plans -/

-- One binary information cell shared by two hidden states: two complete plans.
example : Fintype.card (PureStrategy (fun (_ : Unit) (_ : Unit) => Bool) ()) = 2 := by
  simp

-- Two split binary information cells: four complete plans.
example : Fintype.card (PureStrategy (fun (_ : Unit) (_ : Bool) => Bool) ()) = 4 := by
  simp

-- A plan cannot answer differently at two histories of the same cell.
example (σ : PureStrategy (fun (_ : Unit) (_ : Unit) => Bool) ()) :
    ¬ (σ () = false ∧ σ () = true) := by
  rintro ⟨h0, h1⟩
  exact Bool.false_ne_true (h0.symm.trans h1)

/-! ## A proper occurrence that cuts no cell but is not a singleton entry -/

private def guardNext : Bool → Game
  | false => zeroLeaf
  | true => driver

private def guarded : Game := .decision 0 false guardNext

private def guardedEntry : guarded.Occurrence := some ⟨true, none⟩
private def guardedRepeat : guarded.Occurrence := some ⟨true, some ⟨true, none⟩⟩

private theorem guarded_noCellCut : guarded.NoCellCut guardedEntry := by
  rintro o o' ⟨s, rfl⟩ ⟨x, hx, hx'⟩
  have hx1 : x = ⟨1, false⟩ := by
    rcases s with _ | ⟨_ | _, s⟩
    · exact (Option.some.inj hx).symm
    · cases hx
    · rcases s with _ | ⟨_, ⟨⟩⟩
      · exact (Option.some.inj hx).symm
      · cases hx
  subst hx1
  rcases o' with _ | ⟨_ | _, o'⟩
  · cases hx'
  · cases hx'
  · rcases o' with _ | ⟨_ | _, o'⟩
    · exact guarded.isBelow_refl _
    · cases hx'
    · rcases o' with _ | ⟨_, ⟨⟩⟩
      · exact ⟨some ⟨true, none⟩, rfl⟩
      · cases hx'

private theorem guarded_not_isSingletonEntry : ¬ guarded.IsSingletonEntry guardedEntry := by
  intro h
  have h' := h guardedRepeat ⟨⟨1, false⟩, rfl, rfl⟩
  cases h'

-- No cut alone does not admit a proper root: singleton entry is also required.
example : guarded.NoCellCut guardedEntry ∧ ¬ guarded.IsSingletonEntry guardedEntry ∧
    ¬ guarded.IsSubgameRoot guardedEntry := by
  refine ⟨guarded_noCellCut, guarded_not_isSingletonEntry, ?_⟩
  rintro (h | ⟨hs, -⟩)
  · cases h
  · exact guarded_not_isSingletonEntry hs

/-! ## Chance nodes -/

/-- A fair coin on two hidden states. -/
private noncomputable def fair : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fin.sum_univ_two]; exact ENNReal.inv_two_add_inv_two)

private noncomputable def lottery : Game := .chance fair fun _ => zeroLeaf

private noncomputable def lotteryNext : Bool → Game
  | false => zeroLeaf
  | true => lottery

private noncomputable def lotteryGame : Game := .decision 0 false lotteryNext

-- A chance node below a decision is a proper subgame root.
example : lotteryGame.IsSubgameRoot (some ⟨true, none⟩) := by
  refine Or.inr ⟨fun o ⟨x, hx, _⟩ => ?_, ?_⟩
  · cases hx
  · rintro o o' ⟨s, rfl⟩ ⟨x, hx, -⟩
    rcases s with _ | ⟨_, ⟨⟩⟩ <;> cases hx

/-- Player 1 moves without observing the coin. -/
private noncomputable def hidden : Game := .chance fair fun _ => .decision 1 false fun _ => zeroLeaf

-- The decision after one coin face shares its cell with the other face, so it is not a
-- subgame root; the whole game, rooted at chance, is.
example : ¬ hidden.IsSubgameRoot (some ⟨0, none⟩) := by
  rintro (h | ⟨hs, -⟩)
  · cases h
  · have h' := hs (some ⟨1, none⟩) ⟨⟨1, false⟩, rfl, rfl⟩
    cases h'

example : hidden.IsSubgameRoot hidden.root := hidden.isSubgameRoot_root

/-! ## Entry against fight -/

private def outPay : Fin 2 → ℝ := ![1, 3]
private def fightPay : Fin 2 → ℝ := ![0, 0]
private def accPay : Fin 2 → ℝ := ![2, 1]

private def incumbentE : Game := .decision 1 false fun b => .terminal (if b then accPay else fightPay)

private def entryNext : Bool → Game
  | false => .terminal outPay
  | true => incumbentE

private def entryE : Game := .decision 0 false entryNext

/-- The entrant enters iff `a`; the incumbent accommodates iff `r`. -/
private def plan (a r : Bool) : ∀ i, PureStrategy Acts i := fun i _ => if i = 0 then a else r

private theorem terminal_isNash (v : Fin 2 → ℝ) (σ : ∀ i, PureStrategy Acts i) :
    (ExtensiveFormGame.terminal v : Game).toStrategicGame.IsNash σ := by
  rw [StrategicGame.isNash_iff_update_le]
  intro i s
  rw [toStrategicGame_payoff_of_payoffLaw
      (show (terminal v : Game).payoffLaw _ = PMF.pure v from PMF.pure_map _ _),
    toStrategicGame_payoff_of_payoffLaw
      (show (terminal v : Game).payoffLaw _ = PMF.pure v from PMF.pure_map _ _)]

private theorem incumbent_payoff (σ : ∀ i, PureStrategy Acts i) (i : Fin 2) :
    incumbentE.toStrategicGame.payoff i σ = (if σ 1 false then accPay else fightPay) i :=
  toStrategicGame_payoff_of_payoffLaw
    ((payoffLaw_decision _ _ _ σ).trans
      (show (terminal _ : Game).payoffLaw σ = PMF.pure _ from PMF.pure_map _ _)) i

private theorem entry_payoff (σ : ∀ i, PureStrategy Acts i) (i : Fin 2) :
    entryE.toStrategicGame.payoff i σ =
      (if σ 0 false then (if σ 1 false then accPay else fightPay) else outPay) i := by
  refine toStrategicGame_payoff_of_payoffLaw ?_ i
  refine (payoffLaw_decision _ _ _ σ).trans ?_
  cases σ 0 false
  · exact PMF.pure_map _ _
  · exact (payoffLaw_decision _ _ _ σ).trans (PMF.pure_map _ _)

private def incumbentOcc : entryE.Occurrence := some ⟨true, none⟩

private theorem incumbent_isSingletonEntry : entryE.IsSingletonEntry incumbentOcc := by
  rintro o ⟨x, hx, hx'⟩
  obtain rfl : (⟨1, false⟩ : Σ i, Cells i) = x := Option.some.inj hx
  rcases o with _ | ⟨_ | _, o⟩
  · cases hx'
  · cases hx'
  · rcases o with _ | ⟨_ | _, ⟨⟩⟩
    · rfl
    · cases hx'
    · cases hx'

-- The incumbent's decision is a proper subgame root.
private theorem incumbent_isSubgameRoot : entryE.IsSubgameRoot incumbentOcc := by
  refine Or.inr ⟨incumbent_isSingletonEntry, ?_⟩
  rintro o o' ⟨s, rfl⟩ hc
  rcases s with _ | ⟨_ | _, ⟨⟩⟩
  · obtain rfl := incumbent_isSingletonEntry o' hc
    exact entryE.isBelow_refl _
  · obtain ⟨x, hx, -⟩ := hc
    cases hx
  · obtain ⟨x, hx, -⟩ := hc
    cases hx

theorem outFight_isNash : entryE.toStrategicGame.IsNash (plan false false) := by
  rw [StrategicGame.isNash_iff_update_le]
  intro i s
  rw [entry_payoff, entry_payoff]
  fin_cases i
  · cases h : s false <;> simp [h, plan, fightPay, outPay]
  · simp [plan]

-- Fighting is not a best reply in the incumbent's subgame.
theorem outFight_not_isSubgamePerfect : ¬ entryE.IsSubgamePerfect (plan false false) := by
  intro h
  have hsub := h incumbentOcc incumbent_isSubgameRoot
  change incumbentE.toStrategicGame.IsNash _ at hsub
  rw [StrategicGame.isNash_iff_update_le] at hsub
  have hle := hsub 1 fun _ => true
  rw [incumbent_payoff, incumbent_payoff] at hle
  norm_num [plan, accPay, fightPay] at hle

private theorem incumbent_isNash_accommodate :
    incumbentE.toStrategicGame.IsNash (plan true true) := by
  rw [StrategicGame.isNash_iff_update_le]
  intro i s
  rw [incumbent_payoff, incumbent_payoff]
  fin_cases i
  · simp [plan]
  · cases h : s false <;> simp [h, plan, fightPay, accPay]

-- (In, Accommodate) is a Nash equilibrium at every occurrence, admitted root or not.
theorem inAccommodate_isSubgamePerfect : entryE.IsSubgamePerfect (plan true true) := by
  rintro r -
  rcases r with _ | ⟨_ | _, r⟩
  · change entryE.toStrategicGame.IsNash _
    rw [StrategicGame.isNash_iff_update_le]
    intro i s
    rw [entry_payoff, entry_payoff]
    fin_cases i
    · cases h : s false <;> simp [h, plan, accPay, outPay]
    · cases h : s false <;> simp [h, plan, fightPay, accPay]
  · exact terminal_isNash _ _
  · rcases r with _ | ⟨_ | _, ⟨⟩⟩
    · exact incumbent_isNash_accommodate
    · exact terminal_isNash _ _
    · exact terminal_isNash _ _

example : entryE.toStrategicGame.IsNash (plan true true) :=
  inAccommodate_isSubgamePerfect.isNash

end ExtensiveFormSubgameTests

#print axioms MathlibExt.GameTheory.ExtensiveFormGame.leafOccurrence_injective
#print axioms MathlibExt.GameTheory.ExtensiveFormGame.subtreeAt_graft
#print axioms MathlibExt.GameTheory.ExtensiveFormGame.subtreeAt_leafOccurrence
#print axioms MathlibExt.GameTheory.ExtensiveFormGame.isBelow_root
#print axioms MathlibExt.GameTheory.ExtensiveFormGame.NoCellCut.isBelow_of_sameCell
#print axioms MathlibExt.GameTheory.ExtensiveFormGame.IsPerfectInformation.isSubgameRoot
#print axioms MathlibExt.GameTheory.ExtensiveFormGame.IsSubgamePerfect.isNash
#print axioms MathlibExt.GameTheory.ExtensiveFormGame.expectedPayoff_eq_of_map_eq_pure
#print axioms ExtensiveFormSubgameTests.outFight_isNash
#print axioms ExtensiveFormSubgameTests.outFight_not_isSubgamePerfect
#print axioms ExtensiveFormSubgameTests.inAccommodate_isSubgamePerfect
