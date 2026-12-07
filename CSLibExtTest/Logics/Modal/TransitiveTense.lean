/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.TransitiveTense

namespace Cslib.Modal.Tense.Tests

open Cslib.Logic.Modal Computability

private def edge (x y : Fin 2) : Prop := x = 0 ∧ y = 1
private def atZero (x : Fin 2) (_a : ℕ) : Prop := x = 0
private def p : Formula := .atom 0

-- Backwards and forwards are different at the same endpoint of a directed edge.
example : Satisfies (model edge atZero) 1 (dia .past p) :=
  (satisfies_dia edge atZero 1 .past p).mpr ⟨0, ⟨rfl, rfl⟩, rfl⟩

example : ¬ Satisfies (model edge atZero) 1 (dia .future p) := by
  intro h
  obtain ⟨_, hr, _⟩ := (satisfies_dia edge atZero 1 .future p).mp h
  exact (by decide : (1 : Fin 2) ≠ 0) hr.1

example : Satisfies (model edge atZero) 1 (box .past p) :=
  (satisfies_box edge atZero 1 .past p).mpr fun _ h => h.1

example : Satisfies (model edge atZero) 1 (box .future (⊥ : Formula)) :=
  (satisfies_box edge atZero 1 .future _).mpr fun _ h => (by decide : (1 : Fin 2) ≠ 0) h.1
    |>.elim

private def step (x y : Fin 3) : Prop := x.val + 1 = y.val
private def atLast (x : Fin 3) (_a : ℕ) : Prop := x = 2

-- A length-two path is not enough for the conclusion if the relation misses its shortcut.
example : ¬ Valid step (axiom4 p) := by
  intro h
  have h₂ : Satisfies (model step atLast) 0 (dia .future (dia .future p)) :=
    (satisfies_dia step atLast 0 .future _).mpr
      ⟨1, rfl, (satisfies_dia step atLast 1 .future p).mpr ⟨2, rfl, rfl⟩⟩
  rcases h atLast 0 with hneg | h₁
  · exact hneg h₂
  · obtain ⟨x, hx, hxP⟩ := (satisfies_dia step atLast 0 .future p).mp h₁
    change x = 2 at hxP
    subst x
    change 1 = 2 at hx
    omega

example : axiom4 p ∈ k4t.theorems := Derivable.axiom (Or.inr ⟨p, rfl⟩)

example : Valid (· ≤ · : ℕ → ℕ → Prop) (axiom4 p) :=
  k4t_sound (R := (· ≤ · : ℕ → ℕ → Prop)) (fun {_ _ _} h₁ h₂ => Nat.le_trans h₁ h₂)
    (Derivable.axiom (Or.inr ⟨p, rfl⟩))

example : (kt.extend {p}).theorems ⊇ kt.theorems := fun _ hp => Derivable.axiom (Or.inl hp)

example : p ∈ (kt.extend {p}).theorems := Derivable.axiom (Or.inr (Set.mem_singleton _))

example : kt.IsConsistent := by
  intro h
  have hv := Derivable.valid (fun (_ _ : Unit) => False) (by simp) h
  exact hv (fun _ _ => False) ()

example : code (dia .future p) ≠ code (dia .past p) := by
  intro h
  have he := code_injective h
  cases he

example : ¬ Over 1 (dia .past (.atom 1)) := by
  intro h
  have bad : (1 : ℕ) < 1 := h PUnit.unit
  omega

-- Adding a new axiom enlarges the set of theorems, not just the set of modal axioms.
example : kt ∉ (kt.extend {p}).normalExtensions := by
  intro h
  have hp : p ∈ kt.theorems := h (Derivable.axiom (Or.inr (Set.mem_singleton _)))
  have hv := Derivable.valid (fun (_ _ : Unit) => False) (by simp) hp
  exact hv (fun _ _ => False) ()

example : substitute (fun _ => .atom 2) (dia .past p) = dia .past (.atom 2) := rfl

-- The syntactic calculus, not just the semantics, rules out a possible falsity.
example : (.not (dia .future .false) : Formula) ∈ kt.theorems := kt.not_dia_false .future
example : (.not (dia .past .false) : Formula) ∈ kt.theorems := kt.not_dia_false .past

private def deadEnd : KripkeFrame where
  World := Unit
  nonempty := ⟨()⟩
  rel _ _ := False

-- The one-world dead end validates a box of falsity, but not a diamond of truth.
example : box .future .false ∈ frameTheory ({deadEnd} : Set KripkeFrame) := by
  intro F hF
  have h : F = deadEnd := Set.mem_singleton_iff.mp hF
  subst F
  apply (deadEnd.valid_iff _).mpr
  intro V w
  exact (satisfies_box deadEnd.rel V w .future _).mpr fun _ hr => hr.elim

example : dia .future (⊤ : Formula) ∉ frameTheory ({deadEnd} : Set KripkeFrame) := by
  intro h
  have hv := h deadEnd (Set.mem_singleton _)
  have hd := (deadEnd.valid_iff _).mp hv (fun _ _ => False) ()
  obtain ⟨_, hr, _⟩ := (satisfies_dia deadEnd.rel (fun _ _ => False) () .future _).mp hd
  exact hr

-- A singleton containing falsity is inconsistent, witnessed by its one-element conjunction.
example : ¬kt.IsConsistentSet ({(⊥ : Formula)} : Set Formula) := by
  intro h
  apply h [⊥] (by simp)
  apply kt.tautology
  intro ν
  change ¬(¬(¬False ∨ ¬(¬False))) ∨ False
  tauto

-- The empty property of extensions is decided by constant rejection, for every numeric input.
example : PropertyDecidable kt (∅ : Set Logic) := by
  apply Cslib.Decidability.tm2Decidable_iff_computablePred.mpr
  refine ComputablePred.computable_iff.mpr ⟨fun _ => false, Computable.const false, ?_⟩
  funext n
  simp

private def truthSet (x : Fin 2) : Set Formula := {q | Satisfies (model edge atZero) x q}

private theorem truthSet_consistent (x : Fin 2) : kt.IsConsistentSet (truthSet x) := by
  intro ps hps hbot
  have hi := Derivable.valid edge (by simp) hbot atZero x
  exact Satisfies.imp_iff_imp.mp hi (Satisfies.finiteAnd_iff_forall.mpr hps)

private theorem opposite_inconsistent (q : Formula) :
    (conjoin [q, .not q]).imp .false ∈ kt.theorems := by
  apply kt.tautology
  intro ν
  let a := booleanEval ν q
  change ¬(¬(¬a ∨ ¬(¬(¬¬a ∨ ¬¬False)))) ∨ False
  tauto

private def canonicalPoint (x : Fin 2) : CanonicalWorld kt :=
  ⟨truthSet x, truthSet_consistent x, by
    intro Y hY hcon
    apply Set.Subset.antisymm _ hY
    intro q hq
    by_contra hn
    have hnq : (.not q : Formula) ∈ truthSet x := hn
    have hsub : ∀ p ∈ [q, .not q], p ∈ Y := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hq
      · exact hY hnq
    exact hcon [q, .not q] hsub (opposite_inconsistent q)⟩

-- The two actual truth sets follow the directed edge in the canonical frame of Kₜ.
example : canonicalRel kt (canonicalPoint 0) (canonicalPoint 1) := by
  intro q hq
  exact (satisfies_box edge atZero 0 .future q).mp hq 1 ⟨rfl, rfl⟩

example : ¬canonicalRel kt (canonicalPoint 1) (canonicalPoint 0) := by
  intro h
  have hbox : box .future .false ∈ (canonicalPoint 1).val :=
    (satisfies_box edge atZero 1 .future _).mpr fun _ hr =>
      (by decide : (1 : Fin 2) ≠ 0) hr.1 |>.elim
  exact h .false hbox

-- Past boxes do not constrain these canonical successors: this one holds at the root
-- with no predecessors, but its argument is false at the successor.
example : box .past .false ∈ (canonicalPoint 0).val ∧ .false ∉ (canonicalPoint 1).val :=
  ⟨(satisfies_box edge atZero 0 .past _).mpr fun _ hr =>
    (by decide : (0 : Fin 2) ≠ 1) hr.2 |>.elim, fun h => h⟩

end Cslib.Modal.Tense.Tests
