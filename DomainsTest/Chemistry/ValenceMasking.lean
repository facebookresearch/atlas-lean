/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.ValenceMasking

/-!
# Valence masking on an oxygen pair

With budget O = 2 on two unbonded oxygens, the neighbour mask holds, a single bond
fits the corrected label mask while a triple bond does not, and adding a single bond,
stopping a node, or doing both in sequence preserves admissibility. A triple-bonded
oxygen pair is inadmissible, so not every state reachable from it is admissible:
the zero-step state itself witnesses necessity. The reversed step relation is well
founded at the seed.
-/

@[expose] public section

namespace DomainsTest.Chemistry.ValenceMasking

open Domains.Chemistry.Cheminformatics.ValenceMolecularGraph
open WantedExt.Chemistry.ValenceMaskingWanted

private inductive Atom where
  | O

private def budget : Atom → ℕ
  | .O => 2

private def unbonded : MolecularGraph (Fin 2) Atom where
  atomType := fun _ => .O
  bondOrder _ := none
  loopless _ := rfl

private def seed : State (Fin 2) Atom where
  molecule := unbonded
  closed := ∅

private def tripleMol : MolecularGraph (Fin 2) Atom :=
  unbonded.setBond (u := 0) (v := 1) (by decide) (some .triple)

private def tripleSeed : State (Fin 2) Atom where
  molecule := tripleMol
  closed := ∅

private def addState : State (Fin 2) Atom where
  molecule := seed.molecule.setBond (u := 0) (v := 1) (by decide) (some .single)
  closed := seed.closed

private def stopState : State (Fin 2) Atom where
  molecule := seed.molecule
  closed := insert 0 seed.closed

private def addStopState : State (Fin 2) Atom where
  molecule := addState.molecule
  closed := insert 0 addState.closed

example : seed.molecule.IsAdmissible budget := by decide

example : NeighborAllowed budget seed 0 1 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

example : LabelAllowed budget seed 0 1 BondOrder.single :=
  (WantedExt.Chemistry.ValenceMaskingWanted.isAdmissible_iff_all_reachable
    budget seed).2.1 seed 0 1 ⟨by decide, by decide, by decide, by decide, by decide⟩

example : ¬LabelAllowed budget seed 0 1 BondOrder.triple := by
  intro h
  have hle : BondOrder.triple.val ≤
      min (seed.molecule.implicitValence budget 0) (seed.molecule.implicitValence budget 1) :=
    h.2
  revert hle
  decide

example : Relation.ReflTransGen (Step budget) seed addState :=
  Relation.ReflTransGen.single (Step.add seed 0 1 BondOrder.single (by decide) (by decide)
    ((WantedExt.Chemistry.ValenceMaskingWanted.isAdmissible_iff_all_reachable
      budget seed).2.1 seed 0 1 ⟨by decide, by decide, by decide, by decide, by decide⟩))

example : addState.molecule.IsAdmissible budget :=
  ((WantedExt.Chemistry.ValenceMaskingWanted.isAdmissible_iff_all_reachable
    budget seed).1.mp (by decide)) addState (Relation.ReflTransGen.single
    (Step.add seed 0 1 BondOrder.single (by decide) (by decide)
      ((WantedExt.Chemistry.ValenceMaskingWanted.isAdmissible_iff_all_reachable
        budget seed).2.1 seed 0 1 ⟨by decide, by decide, by decide, by decide, by decide⟩)))

example : Relation.ReflTransGen (Step budget) seed stopState :=
  Relation.ReflTransGen.single (Step.stop seed 0 (by decide))

example : stopState.molecule.IsAdmissible budget :=
  ((WantedExt.Chemistry.ValenceMaskingWanted.isAdmissible_iff_all_reachable
    budget seed).1.mp (by decide)) stopState
    (Relation.ReflTransGen.single (Step.stop seed 0 (by decide)))

example : Relation.ReflTransGen (Step budget) seed addStopState :=
  Relation.ReflTransGen.trans
    (Relation.ReflTransGen.single (Step.add seed 0 1 BondOrder.single (by decide) (by decide)
      ((WantedExt.Chemistry.ValenceMaskingWanted.isAdmissible_iff_all_reachable
        budget seed).2.1 seed 0 1 ⟨by decide, by decide, by decide, by decide, by decide⟩)))
    (Relation.ReflTransGen.single (Step.stop addState 0 (by decide)))

example : addStopState.molecule.IsAdmissible budget :=
  ((WantedExt.Chemistry.ValenceMaskingWanted.isAdmissible_iff_all_reachable
    budget seed).1.mp (by decide)) addStopState (Relation.ReflTransGen.trans
    (Relation.ReflTransGen.single (Step.add seed 0 1 BondOrder.single (by decide) (by decide)
      ((WantedExt.Chemistry.ValenceMaskingWanted.isAdmissible_iff_all_reachable
        budget seed).2.1 seed 0 1 ⟨by decide, by decide, by decide, by decide, by decide⟩)))
    (Relation.ReflTransGen.single (Step.stop addState 0 (by decide))))

example : ¬tripleSeed.molecule.IsAdmissible budget := by
  intro h
  have h0 := h 0
  revert h0
  decide

example : ¬∀ final : State (Fin 2) Atom,
    Relation.ReflTransGen (Step budget) tripleSeed final →
      final.molecule.IsAdmissible budget := by
  intro h_all
  have h_inadm : ¬tripleSeed.molecule.IsAdmissible budget := by
    intro h
    have h0 := h 0
    revert h0
    decide
  exact h_inadm (h_all tripleSeed Relation.ReflTransGen.refl)

example : Acc (fun (b a : State (Fin 2) Atom) => Step budget a b) seed :=
  ((WantedExt.Chemistry.ValenceMaskingWanted.isAdmissible_iff_all_reachable
    budget seed).2.2).apply seed

end DomainsTest.Chemistry.ValenceMasking
