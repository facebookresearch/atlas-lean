/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.SetTheory.Zermelo

/-! Client checks for the pure membership language and the Zermelo and ZF axiom sets. -/

open FirstOrder FirstOrder.Language FirstOrder.Language.SetMembership

set_option maxHeartbeats 50000

example (n : ℕ) : setMembershipLanguage.Functions n = Empty := rfl

example : Subsingleton (setMembershipLanguage.Relations 2) :=
  ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩

example : IsEmpty (setMembershipLanguage.Relations 1) := ⟨fun r => by cases r.down⟩

private def edge (x y : Bool) : Prop := x = false ∧ y = true

example : @memRel Bool (membershipStructure edge) false true :=
  (memRel_membershipStructure edge _ _).mpr ⟨rfl, rfl⟩

example : ¬@Structure.RelMap _ Bool (membershipStructure edge) _ membershipSymbol ![true, false] := by
  let := membershipStructure edge
  rw [relMap_membershipSymbol, memRel_membershipStructure]
  exact fun h => Bool.noConfusion h.1

example : @BoundedFormula.Realize _ Bool (membershipStructure edge) Empty 2
    (memFormula 0 1) Empty.elim ![false, true] := by
  let := membershipStructure edge
  exact (realize_memFormula (0 : Fin 2) 1 ![false, true]).mpr ⟨rfl, rfl⟩

example : ¬@BoundedFormula.Realize _ Bool (membershipStructure edge) Empty 2
    (eqFormula 0 1) Empty.elim ![false, true] := by
  let := membershipStructure edge
  exact fun h => Bool.noConfusion ((realize_eqFormula (0 : Fin 2) 1 ![false, true]).mp h)

example : @BoundedFormula.Realize _ Bool (membershipStructure edge) Empty 1
    (emptyFormula 0) Empty.elim ![false] := by
  let := membershipStructure edge
  exact (realize_emptyFormula 0 ![false]).mpr (fun _ h => Bool.noConfusion h.2)

example : @BoundedFormula.Realize _ Bool (membershipStructure edge) Empty 2
    (successorFormula 0 1) Empty.elim ![false, true] := by
  let := membershipStructure edge
  apply (realize_successorFormula (0 : Fin 2) 1 ![false, true]).mpr
  intro x
  change (x = false ∧ true = true) ↔ (x = false ∧ false = true) ∨ x = false
  cases x <;> decide

example : @BoundedFormula.Realize _ Bool (membershipStructure edge) Empty 1
    (instantiateFormula (⊤ : MembershipFormula Unit) (fun _ => 0)) Empty.elim ![false] := by
  let := membershipStructure edge
  apply (realize_instantiateFormula _ _ _).mpr
  simp

example : @membershipStructure Bool (@memRel Bool (membershipStructure edge)) =
    membershipStructure edge := by
  let := membershipStructure edge
  exact membershipStructure_memRel Bool

-- Pin both directions and the order of variables in each exported characterization.
example (M : Type*) [setMembershipLanguage.Structure M] :
    M ⊨ extensionalitySentence ↔
      ∀ x y, (∀ z, memRel M z x ↔ memRel M z y) → x = y :=
  realize_extensionalitySentence M

example (M : Type*) [setMembershipLanguage.Structure M] :
    M ⊨ emptySentence ↔ ∃ x, ∀ y, ¬memRel M y x :=
  realize_emptySentence M

example (M : Type*) [setMembershipLanguage.Structure M] :
    M ⊨ pairingSentence ↔ ∀ x y, ∃ p, ∀ z,
      memRel M z p ↔ z = x ∨ z = y :=
  realize_pairingSentence M

example (M : Type*) [setMembershipLanguage.Structure M] :
    M ⊨ unionSentence ↔ ∀ x, ∃ y, ∀ z,
      memRel M z y ↔ ∃ a, memRel M a x ∧ memRel M z a :=
  realize_unionSentence M

example (M : Type*) [setMembershipLanguage.Structure M] :
    M ⊨ powersetSentence ↔ ∀ x, ∃ p, ∀ z,
      memRel M z p ↔ ∀ a, memRel M a z → memRel M a x :=
  realize_powersetSentence M

example (M : Type*) [setMembershipLanguage.Structure M] :
    M ⊨ infinitySentence ↔ ∃ w,
      (∃ e, (∀ z, ¬memRel M z e) ∧ memRel M e w) ∧
      ∀ x, memRel M x w → ∃ y,
        (∀ z, memRel M z y ↔ memRel M z x ∨ z = x) ∧ memRel M y w :=
  realize_infinitySentence M

example (M : Type*) [setMembershipLanguage.Structure M] (n : ℕ)
    (φ : MembershipFormula (Fin n ⊕ Unit)) :
    M ⊨ (separationSentence n φ) ↔
      ∀ a : Fin n → M, ∀ x, ∃ y, ∀ z,
        memRel M z y ↔ memRel M z x ∧ φ.Realize (Sum.elim a (fun _ => z)) :=
  realize_separationSentence M n φ

example (M : Type*) [setMembershipLanguage.Structure M] (n : ℕ)
    (φ : MembershipFormula (Fin n ⊕ Unit)) :
    M ⊨ (inductionSentence n φ) ↔
      ∀ a : Fin n → M,
        (∀ x, (∀ y, memRel M y x → φ.Realize (Sum.elim a (fun _ => y))) →
          φ.Realize (Sum.elim a (fun _ => x))) →
        ∀ x, φ.Realize (Sum.elim a (fun _ => x)) :=
  realize_inductionSentence M n φ

example (M : Type*) [setMembershipLanguage.Structure M] (n : ℕ)
    (φ : MembershipFormula (Fin n ⊕ Fin 2)) :
    M ⊨ (replacementSentence n φ) ↔
      ∀ a : Fin n → M, ∀ x,
        (∀ y, memRel M y x → ∃ z, φ.Realize (Sum.elim a ![y, z]) ∧
          ∀ w, φ.Realize (Sum.elim a ![y, w]) → w = z) →
        ∃ b, ∀ z, memRel M z b ↔ ∃ y, memRel M y x ∧ φ.Realize (Sum.elim a ![y, z]) :=
  realize_replacementSentence M n φ

example (M : Type*) [setMembershipLanguage.Structure M] (h : M ⊨ zfTheory) :
    M ⊨ extensionalitySentence ∧ M ⊨ emptySentence ∧ M ⊨ pairingSentence ∧
    M ⊨ unionSentence ∧ M ⊨ powersetSentence ∧ M ⊨ infinitySentence := by
  have hz := ((model_zfTheory_iff M).mp h).1
  obtain ⟨hext, hempty, hpair, hunion, hpow, hinf, _, _⟩ := (model_zermeloTheory_iff M).mp hz
  exact ⟨hext, hempty, hpair, hunion, hpow, hinf⟩

example (M : Type*) [setMembershipLanguage.Structure M] (h : M ⊨ zermeloTheory)
    (hr : ∀ n φ, M ⊨ replacementSentence n φ) : M ⊨ zfTheory :=
  (model_zfTheory_iff M).mpr ⟨h, (model_replacementTheory_iff M).mpr hr⟩

example (n : ℕ) (φ : MembershipFormula (Fin n ⊕ Fin 2)) : replacementSentence n φ ∈ zfTheory :=
  replacementTheory_subset_zfTheory (replacementSentence_mem_replacementTheory n φ)

section

local instance : setMembershipLanguage.Structure Bool := membershipStructure (fun _ _ => True)

example : ¬Bool ⊨ zermeloTheory := by
  intro h
  obtain ⟨x, hx⟩ := (realize_emptySentence Bool).mp
    (h.realize_of_mem _ emptySentence_mem_zermeloTheory)
  exact hx false trivial

example : ¬Bool ⊨ separationSentence 0 ⊥ := by
  intro h
  obtain ⟨y, hy⟩ := (realize_separationSentence Bool 0 ⊥).mp h Fin.elim0 false
  exact Formula.realize_bot.mp ((hy false).mp trivial).2

example : ¬Bool ⊨ inductionSentence 0 ⊥ := by
  intro h
  have hp := (realize_inductionSentence Bool 0 ⊥).mp h Fin.elim0
    (fun x hx => hx x trivial) false
  exact Formula.realize_bot.mp hp

private def outputIsParameter : MembershipFormula (Fin 1 ⊕ Fin 2) :=
  (Term.var (.inr 1)).equal (Term.var (.inl 0))

example : ¬Bool ⊨ replacementSentence 1 outputIsParameter := by
  intro h
  have hr := (realize_replacementSentence Bool 1 outputIsParameter).mp h (fun _ => false) false
  obtain ⟨b, hb⟩ := hr (by
    intro y _
    refine ⟨false, ?_, ?_⟩
    · rfl
    · intro w hw
      exact hw)
  obtain ⟨y, _, hy⟩ := (hb true).mp trivial
  exact Bool.noConfusion (show true = false from hy)

end
