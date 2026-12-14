/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.ValuationPolarity

open Cslib.Modal

private inductive Atom
  | rises | falls | fixed

private def before : KripkeModel Unit Atom where
  nonempty_world := ⟨()⟩
  rel _ _ := True
  valuation _ a := match a with
    | .rises => False
    | .falls | .fixed => True

private def after : KripkeModel Unit Atom where
  nonempty_world := ⟨()⟩
  rel _ _ := True
  valuation _ a := match a with
    | .falls => False
    | .rises | .fixed => True

private def mixed : Formula Atom :=
  .imp (.atom .falls) ((Formula.box (.atom .rises)).or (.atom .fixed))

private theorem mixed_signs : mixed.UsesSigns
    (fun a => a = Atom.rises ∨ a = Atom.fixed) (· = Atom.falls) :=
  ⟨rfl, ⟨⟨Or.inl rfl, trivial⟩, Or.inr rfl⟩⟩

-- The falling atom occurs in the antecedent; the rising atom occurs under a box.
example : after.Valid mixed := by
  apply mixed_signs.valid_transfer (M := before) (N := after) (fun _ _ => Iff.rfl)
  · rintro a (rfl | rfl) _ _ <;> trivial
  · rintro _ rfl _ _
    trivial
  · intro w _
    exact (before.satisfies_or w (.box (.atom .rises)) (.atom .fixed)).mpr (Or.inr trivial)

-- A positive-only classification fails for this implication.
example : ¬ mixed.UsesSigns (fun _ => True) (fun _ => False) := fun h => h.1

-- The falling atom by itself is true before but false after the change.
example : before.Satisfies () (.atom .falls) ∧ ¬after.Satisfies () (.atom .falls) :=
  ⟨trivial, id⟩
