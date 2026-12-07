/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.BunchedImplications

open Cslib Cslib.Logic.BI
open Bunch
open scoped Cslib

namespace BunchedImplicationsTest

private def p : Formula Nat := .atom 0
private def q : Formula Nat := .atom 1
private def r : Formula Nat := .atom 2
private def P : Bunch Nat := .formula p
private def Q : Bunch Nat := .formula q
private def R : Bunch Nat := .formula r

-- Replacing one occurrence leaves the second occurrence of `P` untouched.
private def mixedContext : Bunch.Context Nat := .mulRight P (.addLeft .hole Q)

example : mixedContext.plug R = .mul P (.add R Q) := rfl

example : (mixedContext<[R] : Bunch Nat) = .mul P (.add R Q) := rfl

example {Γ Δ : Bunch Nat} (h : Γ ≡ Δ) :
    (mixedContext<[Γ] : Bunch Nat) ≡ (mixedContext<[Δ] : Bunch Nat) :=
  (LawfulCongruence.covariant (r := CoherentEquiv (Atom := Nat))).elim mixedContext h

example : CoherentEquiv (mixedContext.plug (.mul P .mulUnit)) (mixedContext.plug P) :=
  mixedContext.plug_congr (.trans (.mulComm P .mulUnit) (.mulUnitLeft P))

example : ((.add .addUnit (.mul P (.add Q .mulUnit))) : Bunch Nat).toFormula =
    .and .top (.tensor p (.and q .one)) := rfl

example : (⟨.add P Q, .wand r p⟩ : Judgement Nat).succedent = .wand r p := rfl

example : CoherentEquiv (.mul (.mul P Q) R) (.mul P (.mul Q R)) := .mulAssoc P Q R
example : CoherentEquiv (.add (.add P Q) R) (.add P (.add Q R)) := .addAssoc P Q R

-- Use + and * for the two context operations, in either order, and value every formula at 2.
-- Each interpretation respects both monoid laws, but their two operations need not distribute.
private def weight (swap : Bool) : Bunch Nat → Nat
  | .formula _ => 2
  | .addUnit => if swap then 1 else 0
  | .add Γ Δ => if swap then weight swap Γ * weight swap Δ else weight swap Γ + weight swap Δ
  | .mulUnit => if swap then 0 else 1
  | .mul Γ Δ => if swap then weight swap Γ + weight swap Δ else weight swap Γ * weight swap Δ

private theorem weight_eq (swap : Bool) {Γ Δ : Bunch Nat} (h : CoherentEquiv Γ Δ) :
    weight swap Γ = weight swap Δ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | addAssoc => cases swap <;> first | exact Nat.add_assoc _ _ _ | exact Nat.mul_assoc _ _ _
  | addComm => cases swap <;> first | exact Nat.add_comm _ _ | exact Nat.mul_comm _ _
  | addUnitLeft => cases swap <;> first | exact Nat.zero_add _ | exact Nat.one_mul _
  | mulAssoc => cases swap <;> first | exact Nat.mul_assoc _ _ _ | exact Nat.add_assoc _ _ _
  | mulComm => cases swap <;> first | exact Nat.mul_comm _ _ | exact Nat.add_comm _ _
  | mulUnitLeft => cases swap <;> first | exact Nat.one_mul _ | exact Nat.zero_add _
  | addCongr _ _ ih₁ ih₂ => simp only [weight, ih₁, ih₂]
  | mulCongr _ _ ih₁ ih₂ => simp only [weight, ih₁, ih₂]

example : ¬ CoherentEquiv (.add P (.mul Q R)) (.mul (.add P Q) (.add P R)) := by
  intro h
  have hweight : (6 : Nat) = 16 := weight_eq false h
  cases hweight

example : ¬ CoherentEquiv (.mul P (.add Q R)) (.add (.mul P Q) (.mul P R)) := by
  intro h
  have hweight : (6 : Nat) = 16 := weight_eq true h
  cases hweight

example : ¬ CoherentEquiv (Bunch.addUnit : Bunch Nat) .mulUnit := by
  intro h
  have hweight : (0 : Nat) = 1 := weight_eq false h
  cases hweight

example : CoherentEquiv (.add P Q) (.add Q P) := .addComm P Q

example : CoherentEquiv (.add P .addUnit) P :=
  .trans (.addComm P .addUnit) (.addUnitLeft P)

example : (Context.addRight Q (.mulLeft .hole R) : Context Nat).plug P =
    .add Q (.mul P R) := rfl

example : (.mul (.mul P Q) R : Bunch Nat).toFormula = .tensor (.tensor p q) r := rfl
example : (.add (.add P Q) R : Bunch Nat).toFormula = .and (.and p q) r := rfl

example : (.formula (.or .bot (.imp p q)) : Bunch Nat).toFormula = .or .bot (.imp p q) := rfl

-- Association cannot move a branch across the other operation, even without duplicating leaves.
example : ¬ CoherentEquiv (.mul (.add P Q) R) (.add P (.mul Q R)) := by
  intro h
  have hweight : (8 : Nat) = 6 := weight_eq false h
  cases hweight

example : ¬ CoherentEquiv (.add (.mul P Q) R) (.mul P (.add Q R)) := by
  intro h
  have hweight : (6 : Nat) = 8 := weight_eq false h
  cases hweight

-- Structural units are distinct from the formula leaves that they translate to.
example : ¬ CoherentEquiv (Bunch.addUnit : Bunch Nat) (.formula .top) := by
  intro h
  have hweight : (0 : Nat) = 2 := weight_eq false h
  cases hweight

example : ¬ CoherentEquiv (Bunch.mulUnit : Bunch Nat) (.formula .one) := by
  intro h
  have hweight : (1 : Nat) = 2 := weight_eq false h
  cases hweight

end BunchedImplicationsTest
