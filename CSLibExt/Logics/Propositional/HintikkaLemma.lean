/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.HintikkaSet

/-!
# Hintikka's lemma

Every Hintikka set of propositional formulas is satisfiable: the valuation making exactly the
variables of the set true satisfies every formula of the set. By induction on the formula, a
formula of the set is true and a formula whose negation is in the set is false.

Source: U. Waldmann, *Automated Reasoning*, lecture notes, Max Planck Institute for
Informatics, winter semester 2019/20, Section 3.18, Lemma 3.54 (Hintikka's lemma) with its
proof, p. 98.
-/

@[expose] public section

namespace Cslib.Logic.PL.Tableau

variable {Atom : Type*}

/-- **Hintikka's lemma.** Every Hintikka set $H$ of propositional formulas is satisfiable: some
valuation makes every formula of $H$ true.

Source: U. Waldmann, *Automated Reasoning*, lecture notes, Max Planck Institute for
Informatics, winter semester 2019/20, Section 3.18, Lemma 3.54 (Hintikka's lemma), p. 98. -/
theorem IsHintikkaSet.satisfiable {H : Set (Formula Atom)} (hH : IsHintikkaSet H) :
    ∃ v : Atom → Bool, ∀ F ∈ H, F.evalBool v = true := by
  classical
  let v : Atom → Bool := fun a => decide (Formula.atom a ∈ H)
  -- A formula of `H` is true; a formula whose negation is in `H` is false.
  have key : ∀ F : Formula Atom,
      (F ∈ H → F.evalBool v = true) ∧ (Formula.neg F ∈ H → F.evalBool v = false) := by
    intro F
    induction F with
    | atom a =>
      refine ⟨fun h => by simp [v, h], fun h => ?_⟩
      have : Formula.atom a ∉ H := fun ha => hH.atom_neg_not_mem a ha h
      simp [v, this]
    | top => exact ⟨fun _ => by simp, fun h => absurd h hH.neg_top_not_mem⟩
    | bot => exact ⟨fun h => absurd h hH.bot_not_mem, fun _ => by simp⟩
    | neg G ih =>
      exact ⟨fun h => by simp [ih.2 h], fun h => by simp [ih.1 (hH.mem_of_neg_neg_mem G h)]⟩
    | and G K ihG ihK =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨hG, hK⟩ := hH.alpha _ G K h
          ((propositionalTableau_rule_eq_some_iff _ (.alpha G K)).2 (Or.inl rfl))
        simp [ihG.1 hG, ihK.1 hK]
      · rcases hH.beta _ _ _ h
          ((propositionalTableau_rule_eq_some_iff _ (.beta (.neg G) (.neg K))).2
            (Or.inl ⟨G, K, rfl, rfl, rfl⟩)) with hG | hK
        · simp [ihG.2 hG]
        · simp [ihK.2 hK]
    | or G K ihG ihK =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases hH.beta _ G K h
          ((propositionalTableau_rule_eq_some_iff _ (.beta G K)).2 (Or.inr (Or.inl rfl)))
          with hG | hK
        · simp [ihG.1 hG]
        · simp [ihK.1 hK]
      · obtain ⟨hG, hK⟩ := hH.alpha _ _ _ h
          ((propositionalTableau_rule_eq_some_iff _ (.alpha (.neg G) (.neg K))).2
            (Or.inr (Or.inl ⟨G, K, rfl, rfl, rfl⟩)))
        simp [ihG.2 hG, ihK.2 hK]
    | imp G K ihG ihK =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases hH.beta _ _ K h
          ((propositionalTableau_rule_eq_some_iff _ (.beta (.neg G) K)).2
            (Or.inr (Or.inr ⟨G, rfl, rfl⟩))) with hG | hK
        · simp [ihG.2 hG]
        · simp [ihK.1 hK]
      · obtain ⟨hG, hK⟩ := hH.alpha _ G _ h
          ((propositionalTableau_rule_eq_some_iff _ (.alpha G (.neg K))).2
            (Or.inr (Or.inr ⟨K, rfl, rfl⟩)))
        simp [ihG.1 hG, ihK.2 hK]
  exact ⟨v, fun F hF => (key F).1 hF⟩

end Cslib.Logic.PL.Tableau
