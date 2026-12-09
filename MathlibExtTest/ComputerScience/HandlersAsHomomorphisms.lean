/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.HandlersAsHomomorphisms

/-!
# Tests for handlers as homomorphisms

Integer negation exercises an involution equation, handler uniqueness and adjoint
transposition. A natural-number-indexed operation exercises infinite argument arities.
Two exceptions with distinct natural-number outcomes exercise the free-model
isomorphism, return and raise clauses, uniqueness and characterization of all handlers.

Source: G. Plotkin and M. Pretnar, *Handlers of algebraic effects*, ESOP 2009,
LNCS 5502, pp. 80–94, §§2, 3 and 5.1,
https://homepages.inf.ed.ac.uk/gdp/publications/Effect_Handlers.pdf.
-/

namespace MathlibExtTest.ComputerScience.HandlersAsHomomorphisms

open CategoryTheory AlgebraicEffects

private abbrev involutionTheory : Theory where
  signature :=
    { Op := PUnit
      Param := fun _ => PUnit
      count := fun _ => 1
      Arg := fun _ _ => PUnit }
  Equation := PUnit
  Vars := fun _ => Nat
  lhs := fun _ => .op PUnit.unit PUnit.unit (fun _ _ =>
    .op PUnit.unit PUnit.unit (fun _ _ => .ret 0))
  rhs := fun _ => .ret 0

private abbrev involutionModel : Model involutionTheory where
  carrier := Int
  ops := fun _ _ args => -(args 0 PUnit.unit)
  laws _ g := by
    change - -g 0 = g 0
    exact Int.neg_neg _

example : ∃ (F : Type ⥤ Model involutionTheory) (adj : F ⊣ forget involutionTheory)
    (h : F.obj Nat ⟶ involutionModel),
    h.val (adj.unit.app Nat (0 : Nat)) = (1 : Int) ∧
    h.val (adj.unit.app Nat (2 : Nat)) = (3 : Int) ∧
    h.val ((F.obj Nat).ops PUnit.unit PUnit.unit
      (fun _ _ => adj.unit.app Nat (0 : Nat))) = (-1 : Int) ∧
    h.val ((F.obj Nat).ops PUnit.unit PUnit.unit
      (fun _ _ => (F.obj Nat).ops PUnit.unit PUnit.unit
        (fun _ _ => adj.unit.app Nat (0 : Nat)))) = (1 : Int) ∧
    (∀ k : F.obj Nat ⟶ involutionModel,
      (∀ n : Nat, k.val (adj.unit.app Nat n) = (n : Int) + 1) → k = h) ∧
    (∀ t : adj.toMonad.obj Nat,
      h.val t = ((adj.homEquiv Nat involutionModel).symm
        (TypeCat.ofHom (fun n : Nat => (n : Int) + 1))).val t) := by
  obtain ⟨F, adj, handlers, _⟩ := handlers_as_homomorphisms
  obtain ⟨h, hg, hu, ht⟩ := handlers involutionTheory Nat involutionModel
    (fun n : Nat => (n : Int) + 1)
  have h0 : h.val ((adj involutionTheory).unit.app Nat (0 : Nat)) = (1 : Int) := hg (0 : Nat)
  have h2 : h.val ((adj involutionTheory).unit.app Nat (2 : Nat)) = (3 : Int) := hg (2 : Nat)
  have hop := h.property PUnit.unit PUnit.unit
    (fun _ _ => (adj involutionTheory).unit.app Nat (0 : Nat))
  change h.val (_) = -h.val ((adj involutionTheory).unit.app Nat (0 : Nat)) at hop
  rw [h0] at hop
  have hdouble := h.property PUnit.unit PUnit.unit
    (fun _ _ => ((F involutionTheory).obj Nat).ops PUnit.unit PUnit.unit
      (fun _ _ => (adj involutionTheory).unit.app Nat (0 : Nat)))
  change h.val (_) = -h.val (_) at hdouble
  rw [hop] at hdouble
  exact ⟨F involutionTheory, adj involutionTheory, h, h0, h2, hop, hdouble, hu, ht⟩

private abbrev indexedTheory : Theory where
  signature :=
    { Op := PUnit
      Param := fun _ => PUnit
      count := fun _ => 1
      Arg := fun _ _ => Nat }
  Equation := PUnit
  Vars := fun _ => Nat
  lhs := fun _ => .op PUnit.unit PUnit.unit (fun _ n => .ret n)
  rhs := fun _ => .ret 0

private abbrev indexedModel : Model indexedTheory where
  carrier := Nat
  ops := fun _ _ args => args 0 0
  laws _ _ := rfl

example : ∃ (F : Type ⥤ Model indexedTheory) (adj : F ⊣ forget indexedTheory)
    (h : F.obj Nat ⟶ indexedModel),
    h.val ((F.obj Nat).ops PUnit.unit PUnit.unit
      (fun _ n => adj.unit.app Nat (n + 1))) = (2 : Nat) ∧
    (F.obj Nat).ops PUnit.unit PUnit.unit (fun _ n => adj.unit.app Nat (n + 1)) =
      adj.unit.app Nat (1 : Nat) := by
  obtain ⟨F, adj, handlers, _⟩ := handlers_as_homomorphisms
  obtain ⟨h, hg, _, _⟩ := handlers indexedTheory Nat indexedModel (fun n : Nat => n + 1)
  have hop := h.property PUnit.unit PUnit.unit
    (fun _ n => (adj indexedTheory).unit.app Nat (n + 1))
  change h.val (_) = h.val ((adj indexedTheory).unit.app Nat (1 : Nat)) at hop
  rw [hg (1 : Nat)] at hop
  have law := ((F indexedTheory).obj Nat).laws PUnit.unit
    (fun n : Nat => (adj indexedTheory).unit.app Nat (n + 1))
  exact ⟨F indexedTheory, adj indexedTheory, h, hop, law⟩

private def onRaise : Bool → Nat
  | false => 70
  | true => 40

example : ∃ (F : Type ⥤ Model (exceptionTheory Bool)) (adj : F ⊣ forget (exceptionTheory Bool))
    (i : F.obj Nat ≅ exceptionModel Bool (Nat ⊕ Bool) Sum.inr)
    (h : exceptionModel Bool (Nat ⊕ Bool) Sum.inr ⟶ exceptionModel Bool Nat onRaise),
    i.hom.val (adj.unit.app Nat (2 : Nat)) = Sum.inl (2 : Nat) ∧
    h.val (Sum.inl (2 : Nat)) = (3 : Nat) ∧
    h.val (Sum.inr false) = (70 : Nat) ∧
    h.val (Sum.inr true) = (40 : Nat) ∧
    h.val = Sum.elim (fun n : Nat => n + 1) onRaise ∧
    (∀ k : exceptionModel Bool (Nat ⊕ Bool) Sum.inr ⟶ exceptionModel Bool Nat onRaise,
      (∀ n : Nat, k.val (Sum.inl n) = n + 1) → k = h) := by
  obtain ⟨F, adj, _, exceptions⟩ := handlers_as_homomorphisms
  obtain ⟨i, hi, handlers, _⟩ := exceptions Bool Nat
  obtain ⟨h, hg, hu, hf⟩ := handlers Nat onRaise (fun n : Nat => n + 1)
  refine ⟨F (exceptionTheory Bool), adj (exceptionTheory Bool), i, h,
    hi (2 : Nat), hg 2, ?_, ?_, hf, hu⟩
  · rw [hf]
    rfl
  · rw [hf]
    rfl

example (h : exceptionModel Bool (Nat ⊕ Bool) Sum.inr ⟶ exceptionModel Bool Nat onRaise) :
    h.val = Sum.elim (h.val ∘ Sum.inl) onRaise ∧
    h.val (Sum.inr true) ≠ h.val (Sum.inr false) := by
  obtain ⟨_, _, _, exceptions⟩ := handlers_as_homomorphisms
  obtain ⟨_, _, _, form⟩ := exceptions Bool Nat
  refine ⟨form Nat onRaise h, ?_⟩
  rw [form Nat onRaise h]
  change (40 : Nat) ≠ 70
  decide

end MathlibExtTest.ComputerScience.HandlersAsHomomorphisms
