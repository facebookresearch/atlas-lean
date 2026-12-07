/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.ModelTheory.Semantics
import MathlibExt.ModelTheory.GuardedFragment

namespace GuardedFragmentTest

open FirstOrder FirstOrder.Language.BoundedFormula

private abbrev L := Language.empty
private abbrev Formula := L.BoundedFormula Bool

private def guardXY : Formula 1 := .equal (.var (.inl false)) (.var (.inr 0))
private def bodyX : Formula 1 := .equal (.var (.inl false)) (.var (.inl false))
private def bodyZ : Formula 1 := .equal (.var (.inl true)) (.var (.inl true))

private theorem goodGuard : IsQuantifierGuard 0 1 guardXY bodyX :=
  ⟨.equal _ _, by decide, by decide, by decide⟩

example : (allLast 0 1 (guardXY.imp bodyX)).IsGuarded :=
  .all (k := 0) goodGuard (.atom (.equal _ _))

example : (exLast 0 1 (guardXY ⊓ bodyX)).IsGuarded :=
  .ex (k := 0) goodGuard (.atom (.equal _ _))

-- A guard must mention the named variable used free in the body.
example : ¬ IsQuantifierGuard 0 1 guardXY bodyZ := by
  intro h
  exact (show true ∉ guardXY.freeVarFinset by decide) (h.2.1 (by decide))

-- Equality qualifies, but an implication between equalities does not become an atom.
example : ¬ IsQuantifierGuard 0 1 (guardXY.imp guardXY) bodyX := by
  intro h
  cases h.1

-- Both variables in one quantified block are required, not just the innermost one.
private def guardBoth : Formula 2 := .equal (.var (.inr 0)) (.var (.inr 1))
private def guardLastOnly : Formula 2 := .equal (.var (.inr 1)) (.var (.inr 1))

example : (allLast 0 2 (guardBoth.imp guardLastOnly)).IsGuarded :=
  .all (k := 1) ⟨.equal _ _, by decide, by decide, by decide⟩ (.atom (.equal _ _))

example : ¬ IsQuantifierGuard 0 2 guardLastOnly guardLastOnly := by
  intro h
  exact (show (0 : Fin 2) ∉ guardLastOnly.localVarFinset by decide) (h.2.2.2 0)

-- In an outer scope, guarding the new variable is not enough if the body refers outside.
example : IsQuantifierGuard 1 1 guardBoth guardBoth :=
  ⟨.equal _ _, by decide, by decide, by decide⟩

example : ¬ IsQuantifierGuard 1 1 guardLastOnly guardBoth := by
  intro h
  have outsideBody : (0 : Fin 2) ∈ guardBoth.localVarFinset := by decide
  have outsideGuard : (0 : Fin 2) ∉ guardLastOnly.localVarFinset := by decide
  exact outsideGuard (h.2.2.1 outsideBody)

-- After a quantifier, the bound slot is removed but references to outer slots survive.
example : guardBoth.all.localVarFinset = {0} := by decide
example : guardLastOnly.all.localVarFinset = ∅ := by decide

private inductive Relations : ℕ → Type
  | edge : Relations 2

private abbrev RelLanguage : Language := ⟨fun _ ↦ Empty, Relations⟩

private instance : RelLanguage.Structure Bool where
  funMap f := Empty.elim f
  RelMap _ _ := False

private def edgeGuard : RelLanguage.BoundedFormula Bool 1 :=
  .rel Relations.edge ![.var (.inl false), .var (.inr 0)]

private def reflexiveBody : RelLanguage.BoundedFormula Bool 1 :=
  .equal (.var (.inr 0)) (.var (.inr 0))

example : IsQuantifierGuard 0 1 edgeGuard reflexiveBody :=
  ⟨.rel _ _, by decide, by decide, by decide⟩

-- With no edges, the guarded universal is vacuously true, but the existential has no witness.
example : (allLast 0 1 (edgeGuard.imp reflexiveBody)).Realize id Fin.elim0 := by
  intro a h
  exact h.elim

example : ¬ (exLast 0 1 (edgeGuard ⊓ reflexiveBody)).Realize id Fin.elim0 := by
  intro h
  obtain ⟨_, ha⟩ := realize_ex.mp h
  exact (realize_inf.mp ha).1

end GuardedFragmentTest
