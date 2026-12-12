/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ColoredParseAssociationNormalForms
public meta import CSLibExt.Computability.Languages.ColoredParseAssociationNormalForms

open AssocZone Term
private def l : Term Bool Nat := fork true (fork true (leaf 0) (leaf 1)) (leaf 2)
private def r : Term Bool Nat := fork true (leaf 0) (fork true (leaf 1) (leaf 2))
#guard normal l == normal r
#guard (parts true l).length == 3
#guard (parts false l).length == 1

private def blocked : Term Bool Nat := fork false (leaf 0) (fork true (leaf 1) (leaf 2))
private def crossed : Term Bool Nat := fork true (fork false (leaf 0) (leaf 1)) (leaf 2)
example : ¬Rot blocked crossed := fun h =>
  (by decide : normal blocked≠normal crossed) ((normalize ..).1.mp h)
example : ∃ F : Finset (Term Bool Nat),(∀ s,s ∈ F ↔ parts true s=parts true l) ∧ F.card=2 := by
  have h := zone true l
  change ∃ F : Finset (Term Bool Nat),
    (∀ s,s ∈ F ↔ parts true s=parts true l) ∧ F.card=catalan 2 at h
  simpa only [catalan_two] using h
