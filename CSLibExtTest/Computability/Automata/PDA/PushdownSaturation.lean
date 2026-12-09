/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.PDA.IndexedPushdownSaturation
public meta import CSLibExt.Computability.Automata.PDA.IndexedPushdownSaturation
public meta import CSLibExt.Computability.Automata.PDA.PushdownSaturation
public meta import Mathlib.Data.Finset.Basic
public meta import Mathlib.Data.Fintype.Basic

namespace Cslib.Automata.PushdownSaturation

private abbrev Control := Fin 3
private abbrev Auxiliary := Fin 2
private abbrev Symbol := Fin 5

private def targetAutomaton : StackAutomaton Control Auxiliary Symbol where
  edges := {(Sum.inl 2, 2, Sum.inr 0), (Sum.inr 0, 3, Sum.inr 1)}
  final := {Sum.inr 1}

private def unaryRule : Rule Control Symbol := ⟨0, 0, 1, [1]⟩
private def binaryRule : Rule Control Symbol := ⟨1, 1, 2, [2, 3]⟩
private def popRule : Rule Control Symbol := ⟨0, 4, 0, []⟩
private def inertRule : Rule Control Symbol := ⟨1, 0, 1, [0]⟩
private def rules : Finset (Rule Control Symbol) := {unaryRule, binaryRule, popRule, inertRule}

-- A two-symbol push gives an edge to the end of the full path, not its intermediate state.
-- Its edge enables a second rule in the next round. A pop can produce a control-to-control
-- loop, and a cyclic rewrite without an accepting continuation produces no spurious edge.
#guard decide ((saturate rules targetAutomaton).edges =
  ({(Sum.inl 2, 2, Sum.inr 0), (Sum.inr 0, 3, Sum.inr 1), (Sum.inl 1, 1, Sum.inr 1),
    (Sum.inl 0, 0, Sum.inr 1), (Sum.inl 0, 4, Sum.inl 0)} : Finset (Edge Control Auxiliary Symbol)))

#guard decide ((saturate rules targetAutomaton).final = targetAutomaton.final)
#guard decide ((saturate ∅ targetAutomaton).edges = targetAutomaton.edges)

-- This target has no edges at all. A pop creates a path to a *final control state*.
private def emptyStackTarget : StackAutomaton Control Auxiliary Symbol := ⟨∅, {Sum.inl 0}⟩

#guard decide ((saturate {popRule} emptyStackTarget).edges =
  ({(Sum.inl 0, 4, Sum.inl 0)} : Finset (Edge Control Auxiliary Symbol)))

#guard decide (emptyStackTarget.accepts (0, []))
#guard decide (¬ emptyStackTarget.accepts (0, [4]))
#guard decide ((saturate {popRule} emptyStackTarget).accepts (0, [4]))

private lemma target_noControlEntry : targetAutomaton.NoControlEntry := by
  intro s a p h
  simp [targetAutomaton] at h

private lemma target_accepts : targetAutomaton.accepts (2, [2, 3]) := by
  rw [StackAutomaton.accepts_iff]
  refine ⟨Sum.inr 1, by simp [targetAutomaton], ?_⟩
  rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
  refine ⟨Sum.inr 0, ?_, ?_⟩
  · simp [targetAutomaton]
  · simp [targetAutomaton]

-- An ordinary importer can construct a rewrite path and use the theorem to get acceptance.
example : (saturate rules targetAutomaton).accepts (0, [4, 0]) := by
  apply (saturate_accepts_iff_preStar rules target_noControlEntry (0, [4, 0])).mpr
  refine ⟨(2, [2, 3]), ?_, target_accepts⟩
  exact ((Relation.ReflTransGen.single (Step.rewrite popRule (by simp [rules]) [0])).tail
    (Step.rewrite unaryRule (by simp [rules]) [])).tail
      (Step.rewrite binaryRule (by simp [rules]) [])

-- On a four-symbol push the original step changes the control and leaves the suffix intact;
-- the finite split system has three short rules and reaches exactly the same configuration.
private def longRule : Rule Control Symbol := ⟨0, 4, 1, [0, 1, 2, 3]⟩
private def longRules : List (Rule Control Symbol) := [longRule]

#guard (DenseNormalForm.normalize longRules).length == 3

example : Relation.ReflTransGen (Step (DenseNormalForm.normalize longRules).toFinset)
    (Sum.inl 0, [4, 4]) (Sum.inl 1, [0, 1, 2, 3, 4]) := by
  apply (DenseNormalForm.normalize_reaches_iff longRules (0, [4, 4]) (1, [0, 1, 2, 3, 4])).mpr
  apply Relation.ReflTransGen.single
  exact Step.rewrite longRule (by simp [longRules]) [4]

private local instance : Hashable (Sum Control Auxiliary) where
  hash
    | .inl p => mixHash 0 (hash p)
    | .inr q => mixHash 1 (hash q)

private def rlist : List (Rule Control Symbol) := [unaryRule, binaryRule, popRule, inertRule]
private def elist : List (Edge Control Auxiliary Symbol) :=
  [(Sum.inl 2, 2, Sum.inr 0), (Sum.inr 0, 3, Sum.inr 1)]

-- Reversing the edge list exercises both relative arrival orders of a binary match.
#guard decide ((Indexed.saturateEdges rlist elist).toFinset =
  (saturate rules targetAutomaton).edges)
#guard decide ((Indexed.saturateEdges rlist elist.reverse).toFinset =
  (saturate rules targetAutomaton).edges)

-- The same newly discovered edge can supply both legs; duplicate offers and base edges do
-- not create duplicate results. A final control can accept through a generated control loop.
private def sameLegRule : Rule Control Symbol := ⟨2, 0, 0, [4, 4]⟩

#guard decide ((Indexed.saturateEdges (sameLegRule :: popRule :: rlist) (elist ++ elist)).toFinset =
  ((saturate rules targetAutomaton).edges ∪ {(Sum.inl 2, 0, Sum.inl 0)}))

-- Compute through the larger finite state space, then remove the split controls.
private def longTarget : StackAutomaton Control (Fin 4) Symbol :=
  ⟨{(Sum.inl 1, 0, Sum.inr 0), (Sum.inr 0, 1, Sum.inr 1), (Sum.inr 1, 2, Sum.inr 2),
    (Sum.inr 2, 3, Sum.inr 3)}, {Sum.inr 3}⟩

private def longEdges : List (Edge Control (Fin 4) Symbol) :=
  [(Sum.inl 1, 0, Sum.inr 0), (Sum.inr 0, 1, Sum.inr 1), (Sum.inr 1, 2, Sum.inr 2),
    (Sum.inr 2, 3, Sum.inr 3)]

private local instance : Hashable (Sum Control (Fin 4)) where
  hash
    | .inl p => mixHash 0 (hash p)
    | .inr q => mixHash 1 (hash q)

#guard decide ((Indexed.saturateArbitraryEdges longRules longEdges).toFinset =
  insert (Sum.inl 0, 4, Sum.inr 3) longTarget.edges)
#guard Indexed.derivedOfferCount rlist elist == 3
#guard Indexed.arbitraryOfferCount longRules longEdges == 3

-- The general-case count theorem is usable from an ordinary importer: its premise
-- concerns the input rules, not the opaque implementation's emitted list.
example : Indexed.arbitraryOfferCount longRules longEdges ≤
    (longRules.length + DenseNormalForm.freshCount longRules) +
      (longRules.length + DenseNormalForm.freshCount longRules) *
        ((Fintype.card Control + Fintype.card (Fin 4) + 1) *
          (Fintype.card Control + Fintype.card (Fin 4))) :=
  Indexed.arbitraryOfferCount_le longRules longEdges (by simp [longRules])

example : (⟨(Indexed.saturateArbitraryEdges longRules longEdges).toFinset, longTarget.final⟩ :
    StackAutomaton Control (Fin 4) Symbol).accepts (0, [4]) ↔
      preStar longRules.toFinset longTarget (0, [4]) := by
  apply Indexed.saturateArbitraryEdges_accepts_iff_preStar longRules longTarget longEdges
  · rfl
  · intro s a p h
    simp [longTarget] at h

-- Use the finite-set lift and restriction directly, not the indexed list algorithm.
private abbrev LiftedControl := DenseNormalForm.Control Control 1
private def oldControl : Sum LiftedControl Auxiliary := .inl (.inl 2)
private def freshControl : Sum LiftedControl Auxiliary := .inl (.inr 0)

private def liftSource : StackAutomaton Control Auxiliary Symbol :=
  ⟨targetAutomaton.edges, {Sum.inl 2, Sum.inr 1}⟩

private def lifted : StackAutomaton LiftedControl Auxiliary Symbol :=
  DenseNormalForm.liftAutomaton liftSource

#guard decide (lifted.edges =
  ({(oldControl, 2, Sum.inr 0), (Sum.inr 0, 3, Sum.inr 1)} :
    Finset (Edge LiftedControl Auxiliary Symbol)))
#guard decide (lifted.final = {oldControl, Sum.inr 1})

private def extraFresh : StackAutomaton LiftedControl Auxiliary Symbol :=
  ⟨insert (oldControl, 0, freshControl) (insert (freshControl, 1, Sum.inr 1) lifted.edges),
    insert freshControl lifted.final⟩

#guard decide ((DenseNormalForm.restrictAutomaton extraFresh).edges = liftSource.edges)
#guard decide ((DenseNormalForm.restrictAutomaton extraFresh).final = liftSource.final)

#guard decide ((Indexed.saturateEdges (sameLegRule :: popRule :: rlist) (elist ++ elist)).Nodup)

end Cslib.Automata.PushdownSaturation
