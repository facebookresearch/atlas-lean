/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Hyperspace.RemainderLift.Actions
import Mathlib.Tactic

/-!
# Which two marked actions define a homeomorphism?
-/

public noncomputable section

open Set Function Filter Topology TopologicalSpace OnePoint
open scoped Topology OnePoint symmDiff
namespace Topology.VietorisLift

variable {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
local notation "H" => Compacts (OnePoint D)
local notation "B" => D → Bool

abbrev Agrees (E : H → H) (h : B → B) (π : Finset D → Finset D) : Prop :=
  (∀ b, E (anchor b) = anchor (h b)) ∧ ∀ F, E (label F) = label (π F)

lemma act_unique {E : H → H} {h : B ≃ₜ B} {π : Equiv.Perm (Finset D)} (a : Agrees E h π) :
    E = act h π := by
  funext K; rcases either_label K with ⟨F, rfl⟩ | ⟨b, rfl⟩
  · exact (a.2 F).trans (act_label ..).symm
  · exact (a.1 b).trans (act_anchor ..).symm

/-- **Two prescribed actions extend uniquely exactly when each bit has only finitely many errors.**
Prescribe a homeomorphism of the Boolean remainder and a permutation of all finite labels.
There is a unique homeomorphism of the Vietoris hyperspace with both marked actions if and
only if, at each ordinary coordinate, the permuted label and the prescribed image of its
characteristic function disagree on only finitely many labels. The finite exception set is
allowed to depend on the coordinate.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19′2x, 19.Jx–Kx, printed p. 102, for the base one-point compactification only.
The hyperspace statement here is derived. -/
theorem coordinate_test (h : B ≃ₜ B) (π : Equiv.Perm (Finset D)) :
    (∃! E : H ≃ₜ H, Agrees E h π) ↔ ∀ d, (errors h π d).Finite := by
  constructor
  · rintro ⟨E, a, _⟩; exact necessary ((act_unique a) ▸ E.continuous)
  · intro small; let E := (sufficient small).homeoOfEquivCompactToT2
    refine ⟨E, ⟨act_anchor h π, act_label h π⟩, ?_⟩
    intro G a; apply Homeomorph.ext; exact congrFun (act_unique a)

lemma label_perm (E : H ≃ₜ H) {h : B ≃ₜ B} (a : ∀ b, E (anchor b) = anchor (h b)) :
    ∃ π : Equiv.Perm (Finset D), Agrees E h π := by
  classical
  have lift (F : Finset D) : ∃ G, E (label F) = label G := by
    rcases either_label (E (label F)) with good | ⟨b, eb⟩
    · exact good
    · have eq : E (anchor (h.symm b)) = anchor b :=
        (a _).trans (congrArg anchor (h.apply_symm_apply _))
      exact (disjoint_marks F _ (E.injective (eb.trans eq.symm))).elim
  choose π actF using lift
  have inj : Injective π := fun F G eq =>
    label_inj (E.injective ((actF F).trans ((congrArg label eq).trans (actF G).symm)))
  have sur : Surjective π := by
    intro G; obtain ⟨K, e⟩ := E.surjective (label G)
    rcases either_label K with ⟨F, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨F, label_inj ((actF F).symm.trans e)⟩
    · exact (disjoint_marks G _ (e.symm.trans (a b))).elim
  exact ⟨Equiv.ofBijective π ⟨inj, sur⟩, a, actF⟩

/-- **Remainder liftability is equivalent to a permutation test on finite labels.**
A homeomorphism of the Boolean cube is induced on infinity-containing compact sets by some
whole-hyperspace homeomorphism exactly when there exists a permutation of finite labels
whose action agrees with it modulo finitely many errors at each individual output bit.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19′2x, 19.Jx–Kx, printed p. 102, for the base one-point compactification only.
The hyperspace statement here is derived. -/
theorem lift_test (h : B ≃ₜ B) : (∃ E : H ≃ₜ H, ∀ b, E (anchor b) = anchor (h b)) ↔
    ∃ π : Equiv.Perm (Finset D), ∀ d, (errors h π d).Finite := by
  constructor
  · rintro ⟨E, actE⟩; obtain ⟨π, a⟩ := label_perm E actE
    exact ⟨π, necessary ((act_unique a) ▸ E.continuous)⟩
  · rintro ⟨π, small⟩; obtain ⟨E, a, _⟩ := (coordinate_test h π).mpr small; exact ⟨E, a.1⟩

end Topology.VietorisLift
