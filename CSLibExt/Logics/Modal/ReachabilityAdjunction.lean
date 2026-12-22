/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke
public import Mathlib.Order.GaloisConnection.Basic

/-!
# Reachability adjunction on a Kripke frame

Forward reachability sends a seed set to its least successor-closed superset.
Its right adjoint keeps worlds whose every reachable world belongs to a given
set, producing the greatest successor-closed subset of that set. Both operators
include paths of length zero and agree on their fixed points, the successor-closed sets.
-/

@[expose] public section

namespace Cslib.Modal.KripkeModel

variable {W A : Type*} (M : KripkeModel W A)

/-- Membership is preserved by each accessibility edge. -/
def SuccessorClosed (P : Set W) : Prop := ∀ ⦃x y⦄, x ∈ P → M.rel x y → y ∈ P

/-- The forward image of a seed set under reflexive-transitive reachability. -/
def reachableImage (P : Set W) : Set W :=
  {y | ∃ x ∈ P, Relation.ReflTransGen M.rel x y}

/-- Worlds from which all reachable worlds (including the world itself) lie in `P`. -/
def reachableBox (P : Set W) : Set W :=
  {x | ∀ y, Relation.ReflTransGen M.rel x y → y ∈ P}

/-- Moving reachable worlds forward is left adjoint to testing them by the box. -/
theorem galoisConnection_reachableImage_reachableBox :
    GaloisConnection M.reachableImage M.reachableBox := by
  intro P Q
  constructor
  · intro sub x hx y path
    exact sub ⟨x, hx, path⟩
  · rintro sub y ⟨x, hx, path⟩
    exact sub hx y path

/-- A successor-closed set is closed under any finite path. -/
theorem SuccessorClosed.mem_of_reachable {P : Set W} (closed : M.SuccessorClosed P)
    {x y : W} (start : x ∈ P) (path : Relation.ReflTransGen M.rel x y) : y ∈ P := by
  induction path with
  | refl => exact start
  | tail _ edge ih => exact closed ih edge

/-- The image contains the seeds by the empty path. -/
theorem subset_reachableImage (P : Set W) : P ⊆ M.reachableImage P :=
  fun _ h => ⟨_, h, .refl⟩

/-- The box is a subset of its argument by the empty path. -/
theorem reachableBox_subset (P : Set W) : M.reachableBox P ⊆ P :=
  fun _ h => h _ .refl

/-- Appending one edge keeps a world in the reachable image. -/
theorem successorClosed_reachableImage (P : Set W) : M.SuccessorClosed (M.reachableImage P) := by
  rintro x y ⟨root, seed, path⟩ edge
  exact ⟨root, seed, path.tail edge⟩

/-- Prepending one edge shows that an immediate successor also belongs to the box. -/
theorem successorClosed_reachableBox (P : Set W) : M.SuccessorClosed (M.reachableBox P) := by
  intro x y safe edge z path
  exact safe z ((Relation.ReflTransGen.single edge).trans path)

/-- The image is the least successor-closed set containing the seeds. -/
theorem isLeast_reachableImage (P : Set W) :
    IsLeast {Q : Set W | P ⊆ Q ∧ M.SuccessorClosed Q} (M.reachableImage P) := by
  refine ⟨⟨M.subset_reachableImage P, M.successorClosed_reachableImage P⟩, ?_⟩
  intro Q hQ
  rintro y ⟨x, hx, path⟩
  exact hQ.2.mem_of_reachable M (hQ.1 hx) path

/-- The box is the greatest successor-closed subset of the given set. -/
theorem isGreatest_reachableBox (P : Set W) :
    IsGreatest {Q : Set W | Q ⊆ P ∧ M.SuccessorClosed Q} (M.reachableBox P) := by
  refine ⟨⟨M.reachableBox_subset P, M.successorClosed_reachableBox P⟩, ?_⟩
  intro Q hQ x hx y path
  exact hQ.1 (hQ.2.mem_of_reachable M hx path)

/-- The image is unchanged exactly on successor-closed sets. -/
theorem reachableImage_eq_self_iff (P : Set W) :
    M.reachableImage P = P ↔ M.SuccessorClosed P := by
  constructor
  · intro same
    rw [← same]
    exact M.successorClosed_reachableImage P
  · intro closed
    exact Set.Subset.antisymm ((M.isLeast_reachableImage P).2 ⟨Set.Subset.rfl, closed⟩)
      (M.subset_reachableImage P)

/-- The box is unchanged on the same successor-closed sets. -/
theorem reachableBox_eq_self_iff (P : Set W) :
    M.reachableBox P = P ↔ M.SuccessorClosed P := by
  constructor
  · intro same
    rw [← same]
    exact M.successorClosed_reachableBox P
  · intro closed
    exact Set.Subset.antisymm (M.reachableBox_subset P)
      ((M.isGreatest_reachableBox P).2 ⟨Set.Subset.rfl, closed⟩)

end Cslib.Modal.KripkeModel
