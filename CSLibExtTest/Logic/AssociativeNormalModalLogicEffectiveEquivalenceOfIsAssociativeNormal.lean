/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logic.AssociativeNormalModalLogicEffectiveEquivalenceOfIsAssociativeNormal
import Mathlib.Tactic.Tauto

/-!
# Tests for effective translations of associative normal modal logics

The conjunction algebra gives a concrete associative normal logic with valid associativity
and invalid atoms and falsehood. Tests cover both semantic translations and their code equations.

Source: S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics*, The Journal of Symbolic Logic (2026), pp. 1–26,
https://doi.org/10.1017/jsl.2026.10256; Proposition 2.3, numbered as in
https://arxiv.org/abs/2506.16366v2.
-/

namespace CSLibExtTest.Logic.AssociativeNormalModalLogicEffectiveEquivalenceOfIsAssociativeNormal

open AssociativeModalLogic AssociativeModalLogic.Wanted
open Cslib.Logic.Modal (Proposition)

private def conjunctionAlgebra : BooleanSemigroup Prop where
  product := And
  sup_left a b c := propext (by change ((a ∨ b) ∧ c) ↔ ((a ∧ c) ∨ (b ∧ c)); tauto)
  sup_right a b c := propext (by change (a ∧ (b ∨ c)) ↔ ((a ∧ b) ∨ (a ∧ c)); tauto)
  bot_left _ := propext (by tauto)
  bot_right _ := propext (by tauto)
  assoc _ _ _ := propext (by tauto)

private def conjunctionLogic : Set (Formula ℕ) :=
  {p | AlgebraValid conjunctionAlgebra p}

private theorem propositional_sound (v : ℕ → Prop) (p : Formula ℕ) :
    algebraEval conjunctionAlgebra v p =
      propositionalEval (algebraEval conjunctionAlgebra v) p := by
  induction p with
  | atom n => rfl
  | false => rfl
  | not p ih => exact congrArg Not ih
  | or p q ihp ihq => exact congrArg₂ Or ihp ihq
  | triangle _ _ _ => rfl

private theorem substitution_eval (σ : ℕ → Formula ℕ) (v : ℕ → Prop) (p : Formula ℕ) :
    algebraEval conjunctionAlgebra v (substitute σ p) =
      algebraEval conjunctionAlgebra (fun n => algebraEval conjunctionAlgebra v (σ n)) p := by
  induction p with
  | atom n => rfl
  | false => rfl
  | not p ih => exact congrArg Not ih
  | or p q ihp ihq => exact congrArg₂ Or ihp ihq
  | triangle op args ih => exact congrArg₂ And (ih false) (ih true)

private theorem eval_iff_formula (v : ℕ → Prop) (p q : Formula ℕ) :
    algebraEval conjunctionAlgebra v (Proposition.iff p q) = True ↔
      (algebraEval conjunctionAlgebra v p ↔ algebraEval conjunctionAlgebra v q) := by
  change (¬(¬(¬algebraEval conjunctionAlgebra v p ∨ algebraEval conjunctionAlgebra v q) ∨
    ¬(¬algebraEval conjunctionAlgebra v q ∨ algebraEval conjunctionAlgebra v p))) = True ↔ _
  constructor
  · intro h
    have ht := h ▸ trivial
    tauto
  · intro h
    apply propext
    tauto

private theorem eval_imp_formula (v : ℕ → Prop) (p q : Formula ℕ) :
    algebraEval conjunctionAlgebra v (Proposition.imp p q) = True ↔
      (algebraEval conjunctionAlgebra v p → algebraEval conjunctionAlgebra v q) := by
  change (¬algebraEval conjunctionAlgebra v p ∨ algebraEval conjunctionAlgebra v q) = True ↔ _
  constructor
  · intro h
    have ht := h ▸ trivial
    tauto
  · intro h
    apply propext
    tauto

private theorem conjunction_normal : IsAssociativeNormal conjunctionLogic := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp v
      rw [propositional_sound]
      change propositionalEval (algebraEval conjunctionAlgebra v) p = True
      exact propext (iff_true_intro (hp _))
    · intro p q r v
      apply (eval_iff_formula v _ _).mpr
      change ((algebraEval conjunctionAlgebra v p ∨ algebraEval conjunctionAlgebra v q) ∧
        algebraEval conjunctionAlgebra v r) ↔
        ((algebraEval conjunctionAlgebra v p ∧ algebraEval conjunctionAlgebra v r) ∨
        (algebraEval conjunctionAlgebra v q ∧ algebraEval conjunctionAlgebra v r))
      tauto
    · intro p q r v
      apply (eval_iff_formula v _ _).mpr
      change (algebraEval conjunctionAlgebra v p ∧
        (algebraEval conjunctionAlgebra v q ∨ algebraEval conjunctionAlgebra v r)) ↔
        ((algebraEval conjunctionAlgebra v p ∧ algebraEval conjunctionAlgebra v q) ∨
        (algebraEval conjunctionAlgebra v p ∧ algebraEval conjunctionAlgebra v r))
      tauto
    · intro p v
      apply (eval_iff_formula v _ _).mpr
      change (False ∧ algebraEval conjunctionAlgebra v p) ↔ False
      tauto
    · intro p v
      apply (eval_iff_formula v _ _).mpr
      change (algebraEval conjunctionAlgebra v p ∧ False) ↔ False
      tauto
    · intro p q hp hi v
      apply propext
      change algebraEval conjunctionAlgebra v q ↔ True
      have hpv : algebraEval conjunctionAlgebra v p := hp v ▸ trivial
      have hiv := (eval_imp_formula v p q).mp (hi v)
      tauto
    · intro σ p hp v
      rw [substitution_eval]
      exact hp _
    · intro p q r h v
      apply (eval_imp_formula v _ _).mpr
      change (algebraEval conjunctionAlgebra v p ∧ algebraEval conjunctionAlgebra v r) →
        (algebraEval conjunctionAlgebra v q ∧ algebraEval conjunctionAlgebra v r)
      have hv := (eval_imp_formula v p q).mp (h v)
      tauto
    · intro p q r h v
      apply (eval_imp_formula v _ _).mpr
      change (algebraEval conjunctionAlgebra v r ∧ algebraEval conjunctionAlgebra v p) →
        (algebraEval conjunctionAlgebra v r ∧ algebraEval conjunctionAlgebra v q)
      have hv := (eval_imp_formula v p q).mp (h v)
      tauto
  · intro v
    apply (eval_iff_formula v _ _).mpr
    change ((v 0 ∧ v 1) ∧ v 2) ↔ (v 0 ∧ (v 1 ∧ v 2))
    tauto

private theorem atom_invalid : (Proposition.atom 0 : Formula ℕ) ∉ conjunctionLogic := by
  intro h
  have hv := h (fun _ => False)
  change False = True at hv
  exact hv.mpr trivial

example : EquationalTheory conjunctionLogic (formulaToEquation associativityAxiom) := by
  obtain ⟨_, _, _, _, _, _, hform, _⟩ :=
    effectiveEquivalence_of_isAssociativeNormal conjunctionLogic conjunction_normal
  exact (hform associativityAxiom).mp conjunction_normal.2

example : ¬EquationalTheory conjunctionLogic (formulaToEquation (.atom 0)) := by
  obtain ⟨_, _, _, _, _, _, hform, _⟩ :=
    effectiveEquivalence_of_isAssociativeNormal conjunctionLogic conjunction_normal
  exact fun h => atom_invalid ((hform _).mpr h)

example : ¬EquationalTheory conjunctionLogic (formulaToEquation .false) := by
  obtain ⟨_, _, _, _, _, _, hform, _⟩ :=
    effectiveEquivalence_of_isAssociativeNormal conjunctionLogic conjunction_normal
  intro h
  have hv := (hform .false).mpr h (fun _ => False)
  change False = True at hv
  exact hv.mpr trivial

example : EquationalTheory conjunctionLogic
    (binaryDiamond (binaryDiamond (.atom 0) (.atom 1)) (.atom 2),
      binaryDiamond (.atom 0) (binaryDiamond (.atom 1) (.atom 2))) := by
  obtain ⟨_, _, _, _, _, _, _, heq⟩ :=
    effectiveEquivalence_of_isAssociativeNormal conjunctionLogic conjunction_normal
  exact (heq _).mpr conjunction_normal.2

example : equationToFormula (formulaToEquation (.atom 0)) ∉ conjunctionLogic := by
  obtain ⟨_, _, _, _, _, _, hform, heq⟩ :=
    effectiveEquivalence_of_isAssociativeNormal conjunctionLogic conjunction_normal
  intro h
  exact atom_invalid ((hform _).mpr ((heq _).mpr h))

example : ∃ f g : ℕ → ℕ, Computable f ∧ Computable g ∧
    f (formulaCode (binaryDiamond (.atom 0) (.or .false (.not (.atom 1))))) =
      equationCode (formulaToEquation (binaryDiamond (.atom 0) (.or .false (.not (.atom 1))))) ∧
    g (equationCode (binaryDiamond (.atom 0) (.or .false (.not (.atom 1))), .not .false)) =
      formulaCode (equationToFormula
        (binaryDiamond (.atom 0) (.or .false (.not (.atom 1))), .not .false)) := by
  obtain ⟨f, g, hf, hg, hfc, hgc, _, _⟩ :=
    effectiveEquivalence_of_isAssociativeNormal conjunctionLogic conjunction_normal
  exact ⟨f, g, hf, hg, hfc _, hgc _⟩

end CSLibExtTest.Logic.AssociativeNormalModalLogicEffectiveEquivalenceOfIsAssociativeNormal
