/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

import MathlibExt.CategoryTheory.Bicategory.Conjugate.Prove
/-!
# Tests for `conjugate_close`

Explicit close strategy on nontrivial residue.
-/

namespace CategoryTheory.Bicategory.Conjugate.CloseTests

open CategoryTheory Bicategory
open CategoryTheory.Bicategory.Conjugate

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

def pureMirror {a b : B} (f : a ⟶ b) : f ⟶ f := 𝟙 f

/-- trace: [conjugate.close] closed by the coherence branch -/
#guard_msgs in
set_option trace.conjugate.close true in
example {a b : B} (f : a ⟶ b) :
    (λ_ f).hom ≫ (λ_ f).inv = pureMirror (𝟙 a ≫ f) := by
  conjugate_close [pureMirror]

/-- trace: [conjugate.close] closed by the coherence branch -/
#guard_msgs in
set_option trace.conjugate.close true in
example {a b : B} (f : a ⟶ b) :
    (ρ_ f).hom ≫ (ρ_ f).inv = pureMirror (f ≫ 𝟙 b) := by
  conjugate_close [pureMirror]

/-- trace: [conjugate.close] closed by the coherence branch -/
#guard_msgs in
set_option trace.conjugate.close true in
example {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).hom ≫ (α_ f g h).inv = pureMirror ((f ≫ g) ≫ h) := by
  conjugate_close [pureMirror]

/-- trace: [conjugate.close] closed by the contraction branch -/
#guard_msgs in
set_option trace.conjugate.close true in
example {a b c : B} (h : a ⟶ b) {f g : b ⟶ c} (e : f ≅ g) :
    (h ◁ e.hom) ≫ (h ◁ e.inv) = pureMirror (h ≫ f) := by
  conjugate_close [pureMirror]

theorem notADefinition (n : Nat) : n = n := rfl

/--
error: conjugate_close: `_private.MathlibExtTest.CategoryTheory.Bicategory.Conjugate.CloseTests.0.CategoryTheory.Bicategory.Conjugate.CloseTests.notADefinition` is not an unfoldable definition
-/
#guard_msgs in
example (n : Nat) : n = n := by
  conjugate_close [notADefinition]

example (n : Nat) : n = n := by
  fail_if_success conjugate_close [notADefinition]
  rfl

/-- error: conjugate_close: the explicit list accepts definition names only -/
#guard_msgs in
example (n : Nat) : n = n := by
  conjugate_close [← pureMirror]

example (n : Nat) : n = n := by
  fail_if_success conjugate_close [← pureMirror]
  rfl

def irrelevant : Nat := 0

/-- error: conjugate_close: none of the explicit definitions occurs in the residual goal -/
#guard_msgs in
example (n : Nat) : n = n := by
  conjugate_close [irrelevant]

example (n : Nat) : n = n := by
  fail_if_success conjugate_close [irrelevant]
  rfl

def namedCell {a b : B} {f g : a ⟶ b} (x : f ⟶ g) : f ⟶ g := x

example {a b : B} {f g : a ⟶ b} (x y : f ⟶ g) (h : x = y) : namedCell x = y := by
  fail_if_success conjugate_close [namedCell]
  guard_target =ₛ (namedCell x = y)
  exact h

def countdown : Nat → Nat
  | 0 => 0
  | n + 1 => countdown n

set_option maxHeartbeats 20000 in
-- recursive definition needs higher heartbeat for unfolding attempt
example (n : Nat) (h : countdown n = n) : countdown n = n := by
  fail_if_success conjugate_close [countdown]
  guard_target =ₛ (countdown n = n)
  exact h

end CategoryTheory.Bicategory.Conjugate.CloseTests
