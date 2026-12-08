/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis.Menus
import Mathlib.Tactic.NormNum

/-! # Tests for finite menus -/

open MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis

namespace MathlibExtTest.GameTheory.MechanismDesign.FiniteSynthesis.Menus

example (τ : Fin 5 → Fin 7) : (menu τ).card ≤ 5 := by
  simpa using card_menu_le τ

example (τ : Fin 5 → Fin 7) (out : Fin 7) : (menuWithOutside τ out).card ≤ 6 := by
  simpa using card_menuWithOutside_le τ out

/-- An outside option already on the menu adds nothing. -/
example : menuWithOutside (fun t : Fin 2 ↦ if t = 0 then (0 : Fin 3) else 1) 0 =
    menu (fun t : Fin 2 ↦ if t = 0 then (0 : Fin 3) else 1) :=
  menuWithOutside_eq_of_mem (mem_menu_self _ 0)

/-- Eight item vectors on three items: the menu has eight entries. -/
example : (menu (id : (Fin 3 → Bool) → (Fin 3 → Bool))).card = 8 :=
  (card_menu_indicator 3).2

/-- Swapping the bundles is not truthful, so it is not a choice from its own menu. -/
example : ¬ IsChoice (fun (t : Fin 2) (e : Fin 2) ↦ if e = t then (1 : ℝ) else 0)
    (menu fun t : Fin 2 ↦ if t = 0 then (1 : Fin 2) else 0)
    (fun t : Fin 2 ↦ if t = 0 then (1 : Fin 2) else 0) := by
  rw [isChoice_menu_iff]
  intro h
  have := h 0 1
  norm_num at this

/-- A constant table is truthful, and its menu has one entry. -/
example : IsTruthful (fun (t : Fin 2) (e : Fin 3) ↦ (t : ℝ) * e) (fun _ ↦ 2) ∧
    (menu (fun _ : Fin 2 ↦ (2 : Fin 3))).card = 1 :=
  ⟨fun _ _ ↦ le_rfl, by simp [menu, Finset.image_const Finset.univ_nonempty]⟩

/-! ### Utility ties and designer-preferred choices -/

private def tieUtility (_ : Fin 2) (_ : Fin 2) : ℝ := 0
private def tieScore (_ : Fin 2) (e : Fin 2) : ℝ := if e = 1 then 1 else 0
private def poorChoice : Fin 2 → Fin 2 := fun _ => 0
private def bestChoice : Fin 2 → Fin 2 := fun _ => 1
private noncomputable def uniformWeights (_ : Fin 2) : ℝ := 1 / 2

private theorem poor_isChoice : IsChoice tieUtility Finset.univ poorChoice := by
  intro t
  simp [tieUtility]

private theorem best_isChoice : IsChoice tieUtility Finset.univ bestChoice := by
  intro t
  simp [tieUtility]

/-- Both choices maximize utility, but the arbitrary choice loses all designer value.
Equal nonnegative normalized weights give objective `0` for the poor choice and `1` for best. -/
example : IsChoice tieUtility Finset.univ poorChoice ∧
    IsChoice tieUtility Finset.univ bestChoice ∧
    designerValue uniformWeights tieScore poorChoice = 0 ∧
    designerValue uniformWeights tieScore bestChoice = 1 := by
  refine ⟨poor_isChoice, best_isChoice, ?_, ?_⟩ <;>
    norm_num [designerValue, uniformWeights, tieScore, poorChoice, bestChoice, Fin.sum_univ_two]

/-- The preferred choice maximizes the designer's score at every type among all choices. -/
private theorem best_isPreferred :
    ∀ σ', IsChoice tieUtility Finset.univ σ' → ∀ t,
      tieScore t (σ' t) ≤ tieScore t (bestChoice t) := by
  intro σ' _ t
  simp only [tieScore, bestChoice, ite_true]
  split_ifs <;> norm_num

/-- Apply the table-to-menu theorem to the poor table with outside entry `1`: its menu contains
both entries, and designer-preferred tie selection attains value `1`, not the poor value `0`. -/
example : ∃ σ, IsChoice tieUtility (menuWithOutside poorChoice 1) σ ∧
    designerValue uniformWeights tieScore σ = 1 := by
  have ht : IsTruthful tieUtility poorChoice := fun _ _ => le_rfl
  have hir : IsIR tieUtility 1 poorChoice := fun _ => le_rfl
  obtain ⟨_, _, σ, hs, hb, _⟩ := exists_isChoice_value_ge ht hir uniformWeights
    (fun _ => by norm_num [uniformWeights]) tieScore
  have hmenu : menuWithOutside poorChoice 1 = Finset.univ := by decide +kernel
  rw [hmenu] at hs hb
  have hσ : ∀ t, σ t = 1 := by
    intro t
    have hh := hb bestChoice best_isChoice t
    by_contra hn
    norm_num [tieScore, bestChoice, hn] at hh
  refine ⟨σ, by rw [hmenu]; exact hs, ?_⟩
  norm_num [designerValue, uniformWeights, tieScore, hσ, Fin.sum_univ_two]

/-! ### Signed weights break the aggregate preferred-selection guarantee -/

private def signedWeights (t : Fin 2) : ℝ := if t = 0 then -1 else 0
private def originalTable : Fin 2 → Fin 2 := id

/-- The original truthful/IR table has value `0`, while the pointwise preferred choice has
value `-1` under weights `(-1, 0)`: nonnegative weights are essential, not a cosmetic premise. -/
example : IsTruthful tieUtility originalTable ∧ IsIR tieUtility 0 originalTable ∧
    (∀ σ', IsChoice tieUtility Finset.univ σ' → ∀ t,
      tieScore t (σ' t) ≤ tieScore t (bestChoice t)) ∧
    designerValue signedWeights tieScore bestChoice <
      designerValue signedWeights tieScore originalTable := by
  refine ⟨fun _ _ => le_rfl, fun _ => le_rfl, best_isPreferred, ?_⟩
  norm_num [designerValue, signedWeights, tieScore, originalTable, bestChoice, Fin.sum_univ_two]

/-- No designer-preferred utility choice can satisfy the usual nondecreasing-value conclusion
on this signed input, even though all truthfulness, participation and menu assumptions hold. -/
example : ¬ ∃ σ, IsChoice tieUtility (menuWithOutside originalTable 0) σ ∧
    (∀ σ', IsChoice tieUtility (menuWithOutside originalTable 0) σ' → ∀ t,
      tieScore t (σ' t) ≤ tieScore t (σ t)) ∧
    designerValue signedWeights tieScore originalTable ≤
      designerValue signedWeights tieScore σ := by
  rintro ⟨σ, _, hb, hle⟩
  have hmenu : menuWithOutside originalTable 0 = Finset.univ := by decide +kernel
  rw [hmenu] at hb
  have hσ : σ 0 = 1 := by
    have hh := hb bestChoice best_isChoice 0
    by_contra hn
    norm_num [tieScore, bestChoice, hn] at hh
  norm_num [designerValue, signedWeights, tieScore, originalTable, hσ, Fin.sum_univ_two] at hle

/-! ### Single-agent Rule bridges -/

private abbrev BuyerTypes (_ : Unit) := Fin 2
private def buyerValue : ∀ _ : Unit, Fin 2 → Bool → ℝ :=
  fun _ t o => if o then (if t = 0 then 2 else 3) else 0
private noncomputable def priceOne : Rule BuyerTypes Bool :=
  diracRule (fun _ => true) (fun _ _ => 1)
private noncomputable def outsideContract : Contract Unit Bool := (.single false, 0)

private theorem priceOne_dsic :
    MathlibExt.GameTheory.MechanismDesign.IsDominantStrategyIncentiveCompatible
      (payoff buyerValue) priceOne := by
  intro i r s
  simp [priceOne]

/-- The real direct rule's DSIC predicate transfers to table truthfulness. -/
example : IsTruthful (payoff buyerValue ()) (toTable priceOne) :=
  (dsic_iff_isTruthful_toTable buyerValue priceOne).mp priceOne_dsic

/-- The explicit outside contract has utility zero; the same real rule is IR both in the
profilewise predicate and in the table's outside-entry inequality. -/
example : ParticipatesAt buyerValue (some 0) priceOne ∧
    IsIR (payoff buyerValue ()) outsideContract (toTable priceOne) := by
  have hc : ∀ s, payoff buyerValue () s outsideContract = 0 := by
    intro s
    simp [payoff, outsideContract, buyerValue, Finsupp.single_apply]
  have hir : ParticipatesAt buyerValue (some 0) priceOne := by
    intro i r
    simp [priceOne, buyerValue]
    split_ifs <;> norm_num
  exact ⟨hir, (participatesAt_iff_isIR_toTable buyerValue 0 outsideContract hc priceOne).mp hir⟩

/-- The bridge uses the given normalized profile prior and the actual contract charge as score.
This sale rule always charges one, including at reports of zero prior weight. -/
example (p : Convexity.StdSimplex ℝ (Reports BuyerTypes)) :
    objective p (fun _ _ => 0) (fun _ _ => 1) priceOne =
      designerValue (fun s => p.weights (fun _ => s)) (fun _ c => c.2 ()) (toTable priceOne) := by
  simpa using objective_eq_designerValue_toTable p (fun _ _ => 0) (fun _ _ => 1) priceOne

/-- A choice and an offered outside entry give the full truthfulness/IR/image/size conjunction. -/
example : IsTruthful tieUtility bestChoice ∧ IsIR tieUtility 0 bestChoice ∧
    menuWithOutside bestChoice 0 ⊆ Finset.univ ∧ (menuWithOutside bestChoice 0).card ≤ 2 := by
  simpa using best_isChoice.isTruthful_isIR (out := 0) (Finset.mem_univ 0)

/-- A utility-maximizing choice from `{0}` need not beat outside entry `1` when that entry is
not offered. The `out ∈ M` premise of the full menu-to-table theorem is necessary. -/
example : IsChoice tieScore {0} poorChoice ∧ ¬ IsIR tieScore 1 poorChoice := by
  constructor
  · intro t
    simp [tieScore, poorChoice]
  · intro h
    have hh := h 0
    norm_num [tieScore, poorChoice] at hh

end MathlibExtTest.GameTheory.MechanismDesign.FiniteSynthesis.Menus
