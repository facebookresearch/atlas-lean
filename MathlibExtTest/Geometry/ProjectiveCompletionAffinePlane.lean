/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.ProjectiveCompletionAffinePlane

/-!
# Tests for projective completion

The four-point affine plane completes to a projective plane. The examples in
`MathlibExtTest.Geometry.ProjectiveCompletionAffinePlane` check parallelism, affine and ideal
incidence, and the canonical equivalences after deleting any line of this completion.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.ProjectiveCompletionAffinePlane

open WantedExt.Geometry.ProjectiveCompletionAffinePlaneWanted

private instance affineMembership : Membership (Fin 4) (Fin 6) where
  mem := fun l P =>
    match l.val with
    | 0 => P = 0 ∨ P = 1
    | 1 => P = 0 ∨ P = 2
    | 2 => P = 0 ∨ P = 3
    | 3 => P = 1 ∨ P = 2
    | 4 => P = 1 ∨ P = 3
    | _ => P = 2 ∨ P = 3

private instance affineDecidable (P : Fin 4) (l : Fin 6) : Decidable (P ∈ l) := by
  unfold Membership.mem affineMembership
  dsimp only
  split <;> infer_instance

private instance affine : AffinePlane (Fin 4) (Fin 6) where
  line_unique := by unfold ExistsUnique; decide
  playfair := by unfold ExistsUnique; decide
  exists_noncollinear := by decide

example : Equivalence (AffineParallel (Fin 4) (Fin 6)) :=
  (projective_completion_of_affine_plane.{0, 0, 0, 0}.1 (Fin 4) (Fin 6)).1

private abbrev FanoPoint := CompletionPoint (Fin 4) (Fin 6)

private abbrev FanoLine := CompletionLine (Fin 6)

private noncomputable instance fano :
    Configuration.ProjectivePlane (CompletionPoint (Fin 4) (Fin 6)) (CompletionLine (Fin 6)) :=
  Classical.choice (projective_completion_of_affine_plane.{0, 0, 0, 0}.1 (Fin 4) (Fin 6)).2

private def horizon : {S : Set (Fin 6) // IsParallelClass (Fin 4) (Fin 6) S} :=
  ⟨{l | AffineParallel (Fin 4) (Fin 6) 0 l}, 0, rfl⟩

example : (Sum.inl (0 : Fin 4) : CompletionPoint (Fin 4) (Fin 6)) ∈ some (0 : Fin 6) := by
  change (0 : Fin 4) = 0 ∨ (0 : Fin 4) = 1
  decide

example : (Sum.inl (2 : Fin 4) : CompletionPoint (Fin 4) (Fin 6)) ∉ some (0 : Fin 6) := by
  change ¬ ((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 1)
  decide

example : (Sum.inl (0 : Fin 4) : FanoPoint) ∉ (none : FanoLine) := by
  exact not_false

example : (Sum.inr horizon : FanoPoint) ∈ (none : FanoLine) := by
  trivial

example : (Sum.inr horizon : CompletionPoint (Fin 4) (Fin 6)) ∈ some (0 : Fin 6) := by
  exact Or.inl rfl

example : (Sum.inr horizon : CompletionPoint (Fin 4) (Fin 6)) ∈ some (5 : Fin 6) := by
  change AffineParallel (Fin 4) (Fin 6) 0 5
  unfold AffineParallel
  decide

example : (Sum.inr horizon : CompletionPoint (Fin 4) (Fin 6)) ∉ some (1 : Fin 6) := by
  change ¬ AffineParallel (Fin 4) (Fin 6) 0 1
  unfold AffineParallel
  decide

example (m : FanoLine) :
    AffinePlane (DeletedPoint FanoPoint FanoLine m)
      (DeletedLine FanoLine m) :=
  (projective_completion_of_affine_plane.{0, 0, 0, 0}.2
    FanoPoint FanoLine m).1

example (m : FanoLine) :
    ∃ (eP : CompletionPoint
        (DeletedPoint FanoPoint FanoLine m)
        (DeletedLine FanoLine m) ≃ FanoPoint)
      (eL : CompletionLine (DeletedLine FanoLine m) ≃ FanoLine),
      eL none = m ∧
        (∀ l : DeletedLine FanoLine m, eL (some l) = l.val) ∧
          (∀ X : DeletedPoint FanoPoint FanoLine m,
            eP (Sum.inl X) = X.val ∧ eP.symm X.val = Sum.inl X ∧ eP (Sum.inl X) ∉ m) ∧
            (∀ S : {S : Set (DeletedLine FanoLine m) //
                IsParallelClass
                  (DeletedPoint FanoPoint FanoLine m)
                  (DeletedLine FanoLine m) S}, eP (Sum.inr S) ∈ m) ∧
              (∀ (X : DeletedPoint FanoPoint FanoLine m)
                (l : DeletedLine FanoLine m),
                (eP (Sum.inl X) ∈ eL (some l)) ↔ X ∈ l) ∧
                ∀ (S : {S : Set (DeletedLine FanoLine m) //
                    IsParallelClass
                      (DeletedPoint FanoPoint FanoLine m)
                      (DeletedLine FanoLine m) S})
                  (l : DeletedLine FanoLine m),
                  (eP (Sum.inr S) ∈ eL (some l)) ↔ l ∈ S.val := by
  obtain ⟨eP, eL, hnone, hsome, hpoint, hinc⟩ :=
    (projective_completion_of_affine_plane.{0, 0, 0, 0}.2
      FanoPoint FanoLine m).2
  refine ⟨eP, eL, hnone, hsome, ?_, ?_, ?_, ?_⟩
  · intro X
    refine ⟨hpoint X, ?_, ?_⟩
    · rw [← hpoint X, Equiv.symm_apply_apply]
    · rw [hpoint X]
      exact X.property
  · intro S
    simpa only [hnone] using (hinc (Sum.inr S) none).mp trivial
  · intro X l
    exact (hinc (Sum.inl X) (some l)).symm
  · intro S l
    exact (hinc (Sum.inr S) (some l)).symm

end MathlibExtTest.Geometry.ProjectiveCompletionAffinePlane
