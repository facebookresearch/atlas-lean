/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Weihrauch.RepresentedSpace

/-! # Tests for represented spaces and realizers -/

namespace CSLibExtTest.Computability.Weihrauch

open Cslib.Weihrauch
open scoped SetRel

private def allAnswers : SetRel Unit Bool := Set.univ

private def acceptsTrue : SetRel Bool Unit := {p | p.1 = true}

/-- The ordinary relational composite succeeds along the supported branch, but the
sequential composite fails because the other possible answer is not supported. -/
example : () ~[allAnswers ○ acceptsTrue] () ∧
    () ∉ (allAnswers.strongComp acceptsTrue).dom := by
  refine ⟨⟨true, Set.mem_univ _, rfl⟩, ?_⟩
  rw [SetRel.dom_strongComp]
  intro h
  have hcore : ∀ ⦃b : Bool⦄, () ~[allAnswers] b → b ∈ acceptsTrue.dom :=
    SetRel.mem_core.mp h.2
  obtain ⟨_, hbad⟩ := hcore (b := false) (Set.mem_univ _)
  exact Bool.false_ne_true hbad

private def firstEntry : Representation ℕ where
  decode := PFun.lift fun p => p 0
  surjective n := ⟨fun _ => n, Part.mem_some_iff.mpr rfl⟩

/-- The two components of a product name can decode to different points. -/
example : (2, 7) ∈ (firstEntry.prod firstEntry).decode
    (interleave (fun _ => 2) (fun _ => 7)) := by
  rw [mem_prod_decode_interleave]
  exact ⟨Part.mem_some_iff.mpr rfl, Part.mem_some_iff.mpr rfl⟩

/-- A map returning a constant name cannot realize identity on all inputs. -/
example : ¬ Realizes firstEntry firstEntry (PFun.lift fun _ => fun _ => 0)
    (SetRel.id : SetRel ℕ ℕ) := by
  intro h
  have hname : (1 : ℕ) ∈ firstEntry.decode (fun _ => 1) := Part.mem_some_iff.mpr rfl
  obtain ⟨q, y, hq, hy, hxy⟩ := h hname ⟨1, rfl⟩
  have hq' : q = fun _ => 0 := Part.mem_some_iff.mp hq
  subst q
  have hy' : y = 0 := Part.mem_some_iff.mp hy
  have he : (1 : ℕ) = y := hxy
  exact Nat.one_ne_zero (he.trans hy')

private def doubleAnswer : SetRel ℕ ℕ := {p | p.2 = 2 * p.1}

/-- A product answer must answer each coordinate's own problem. -/
example : ((1, 2), (2, 4)) ∈ doubleAnswer.problemProd doubleAnswer ∧
    ((1, 2), (3, 4)) ∉ doubleAnswer.problemProd doubleAnswer ∧
    ((1, 2), (2, 5)) ∉ doubleAnswer.problemProd doubleAnswer := by
  refine ⟨⟨rfl, rfl⟩, fun h => ?_, fun h => ?_⟩
  · exact absurd (show (3 : ℕ) = 2 * 1 from h.1) (by decide)
  · exact absurd (show (5 : ℕ) = 2 * 2 from h.2) (by decide)

/-- The identity map on names realizes the identity problem. -/
example : Realizes firstEntry firstEntry (PFun.id _) (SetRel.id : SetRel ℕ ℕ) := by
  intro p x hx _
  exact ⟨p, x, Part.mem_some_iff.mpr rfl, hx, rfl⟩

private def oneNameMap : (ℕ → ℕ) →. (ℕ → ℕ) := PFun.lift fun p =>
  if p 1 = 0 then p else fun _ => 0

/-- Being right on the name whose tail is zero is not enough: the map must work on all names. -/
example : (∀ x : ℕ, ∃ p, x ∈ firstEntry.decode p ∧
    ∃ q y, q ∈ oneNameMap p ∧ y ∈ firstEntry.decode q ∧ x ~[(SetRel.id : SetRel ℕ ℕ)] y) ∧
    ¬ Realizes firstEntry firstEntry oneNameMap (SetRel.id : SetRel ℕ ℕ) := by
  constructor
  · intro x
    let p : ℕ → ℕ := fun n => if n = 0 then x else 0
    exact ⟨p, Part.mem_some_iff.mpr rfl, p, x,
      Part.mem_some_iff.mpr (by simp [p]), Part.mem_some_iff.mpr rfl, rfl⟩
  · intro h
    have hname : (1 : ℕ) ∈ firstEntry.decode (fun _ => 1) := Part.mem_some_iff.mpr rfl
    obtain ⟨q, y, hq, hy, hxy⟩ := h hname ⟨1, rfl⟩
    have hq' : q = fun _ => 0 := by simpa [oneNameMap] using hq
    subst q
    have hy' : y = 0 := Part.mem_some_iff.mp hy
    have he : (1 : ℕ) = y := hxy
    exact Nat.one_ne_zero (he.trans hy')

end CSLibExtTest.Computability.Weihrauch
