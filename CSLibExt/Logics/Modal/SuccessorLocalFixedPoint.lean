/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke
public import Mathlib.Order.FixedPoints

/-!
# Successor-local equations on well-founded Kripke frames

A predicate transformer is successor-local when its value at a world depends only
on the argument at that world's immediate successors. If outgoing accessibility
is well-founded, such a transformer has a unique semantic fixed point, even if it
is not monotone. Any two fixed points agree at an accessible world even when the
entire relation is not well-founded.
-/

@[expose] public section

namespace Cslib.Modal.KripkeModel

variable {W A : Type*} (M : KripkeModel W A)

/-- Agreement at all immediate successors is sufficient to compute the value at the world. -/
def SuccessorLocal (F : Set W → Set W) : Prop :=
  ∀ x P Q, (∀ y, M.rel x y → (y ∈ P ↔ y ∈ Q)) → (x ∈ F P ↔ x ∈ F Q)

/-- Fixed points agree locally, provided recursion along outgoing edges is accessible there. -/
theorem SuccessorLocal.agree_of_fixed {F : Set W → Set W} (rule : M.SuccessorLocal F)
    {P Q : Set W} (fixedP : F P = P) (fixedQ : F Q = Q) {x : W}
    (available : Acc (fun y z => M.rel z y) x) : x ∈ P ↔ x ∈ Q := by
  induction available with
  | intro z _ ih =>
    simpa only [fixedP, fixedQ] using rule z P Q (fun y edge => ih y edge)

/-- Solve from the successors. The temporary predicate is false outside those successors;
locality makes its values there irrelevant. -/
noncomputable def successorLocalSolution (F : Set W → Set W)
    (terminating : WellFounded fun y x => M.rel x y) : Set W :=
  {x | terminating.fix (C := fun _ => Prop) (fun z recur =>
    z ∈ F {y | ∃ edge : M.rel z y, recur y edge}) x}

/-- The recursively defined predicate solves the equation on every world. -/
theorem successorLocalSolution_fixed {F : Set W → Set W} (rule : M.SuccessorLocal F)
    (terminating : WellFounded fun y x => M.rel x y) :
    F (M.successorLocalSolution F terminating) = M.successorLocalSolution F terminating := by
  ext x
  let solution := M.successorLocalSolution F terminating
  let restricted : Set W := {y | ∃ _ : M.rel x y, y ∈ solution}
  have agrees : ∀ y, M.rel x y → (y ∈ restricted ↔ y ∈ solution) := by
    intro y edge
    exact ⟨fun ⟨_, yes⟩ => yes, fun yes => ⟨edge, yes⟩⟩
  have unfoldAt : x ∈ solution ↔ x ∈ F restricted := by
    change x ∈ M.successorLocalSolution F terminating ↔ _
    conv_lhs => rw [successorLocalSolution, Set.mem_ofPred_eq, WellFounded.fix_eq]
    rfl
  exact (rule x restricted solution agrees).symm.trans unfoldAt.symm

/-- A successor-local transformer has exactly one fixed point on a well-founded frame. -/
theorem existsUnique_successorLocal_fixedPoint {F : Set W → Set W} (rule : M.SuccessorLocal F)
    (terminating : WellFounded fun y x => M.rel x y) : ∃! P, F P = P := by
  refine ⟨M.successorLocalSolution F terminating, M.successorLocalSolution_fixed rule terminating,
    fun Q fixedQ => ?_⟩
  ext x
  exact rule.agree_of_fixed M fixedQ (M.successorLocalSolution_fixed rule terminating)
    (terminating.apply x)

/-- For a monotone successor-local transformer, the least and greatest fixed points agree. -/
theorem lfp_eq_gfp_of_successorLocal (F : Set W →o Set W) (rule : M.SuccessorLocal F)
    (terminating : WellFounded fun y x => M.rel x y) : F.lfp = F.gfp := by
  ext x
  exact rule.agree_of_fixed M F.map_lfp F.map_gfp (terminating.apply x)

end Cslib.Modal.KripkeModel
