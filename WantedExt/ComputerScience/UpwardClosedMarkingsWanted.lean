/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Semantics.PlaceTransitionNet
public import Mathlib.Order.Minimal
public import Mathlib.Order.UpperLower.Basic

/-!
# Upward-closed sets of markings
-/

public section

namespace Cslib.PlaceTransitionNet

/-- **Upward-closed sets of markings are determined by their minimal elements.**

Two upward-closed sets of markings of an ordinary Petri net with finitely many
places and transitions are equal if and only if they have the same minimal markings.
Upward closure means that membership is preserved when token counts increase
placewise. A minimal marking belongs to the set and has no distinct member of the
set below it placewise; these are Mathlib's `IsUpperSet` and `Minimal` predicates.

Source: J. Esparza, *Petri Nets*, lecture notes, Technical University of Munich,
version of 18 June 2019, Definition 3.2.13 and the observation following it, p. 60,
https://archive.model.in.tum.de/um/courses/petri/SS2019/PNSkript.pdf. -/
theorem_wanted upwardClosed_eq_iff_minimal {P T : Type*} [Fintype P] [Fintype T]
    (N : Cslib.MarkedPlaceTransitionNet P T) (hN : N.toPlaceTransitionNet.IsOrdinary)
    (S S' : Set (Marking P)) (hS : IsUpperSet S) (hS' : IsUpperSet S') :
    S = S' ↔ ∀ M : Marking P, Minimal (fun M' => M' ∈ S) M ↔ Minimal (fun M' => M' ∈ S') M

end Cslib.PlaceTransitionNet
