/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Hyperspace.RemainderLift.Enumeration
import Mathlib.Tactic

/-!
# Liftable translations of the hyperspace remainder
-/

public noncomputable section

open Set Function Filter Topology TopologicalSpace OnePoint
open scoped Topology OnePoint symmDiff
namespace Topology.VietorisLift

variable {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
local notation "H" => Compacts (OnePoint D)
local notation "B" => D → Bool

lemma lift_involution {T : Set D} {π : Equiv.Perm (Finset D)} (inv : Involutive π)
    (small : ∀ d, (errors (flip T) π d).Finite) :
    ∃ E : H ≃ₜ H, Involutive E ∧ Agrees E (flip T) π := by
  obtain ⟨E, a, _⟩ := (coordinate_test (translation T) π).mpr small
  refine ⟨E, ?_, a⟩; intro K; rcases either_label K with ⟨F, rfl⟩ | ⟨b, rfl⟩
  · rw [a.2, a.2, inv F]
  · rw [a.1, a.1]; exact congrArg anchor (flip_twice T b)

/-- **A remainder translation lifts exactly when the base is countable or its mask is finite.**
For a discrete base and any set of coordinates to flip, some homeomorphism of the full
compact Vietoris hyperspace acts by that translation on the infinity-containing remainder
if and only if the base is countable or the set to be flipped is finite. Whenever a lift
exists one can choose a lift whose square is the identity on the entire hyperspace.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19′2x, 19.Jx–Kx, printed p. 102, for the base one-point compactification only.
The hyperspace statement here is derived. -/
theorem liftability (T : Set D) :
    ((∃ E : H ≃ₜ H, ∀ b, E (anchor b) = anchor (flip T b)) ↔ Countable D ∨ T.Finite) ∧
    ((Countable D ∨ T.Finite) → ∃ E : H ≃ₜ H, Involutive E ∧
      ∀ b, E (anchor b) = anchor (flip T b)) := by
  have get (h : Countable D ∨ T.Finite) : ∃ E : H ≃ₜ H, Involutive E ∧
      ∀ b, E (anchor b) = anchor (flip T b) := by
    have p : ∃ π : Equiv.Perm (Finset D), Involutive π ∧ ∀ d, (errors (flip T) π d).Finite := by
      rcases h with cnt | fin
      · exact countable_toggle T
      · exact finite_toggle T fin
    obtain ⟨π, i, s⟩ := p; obtain ⟨E, v, a⟩ := lift_involution i s; exact ⟨E, v, a.1⟩
  refine ⟨⟨?_, ?_⟩, get⟩
  · intro lifts; obtain ⟨π, s⟩ := (lift_test (translation T)).mp lifts
    exact translation_obstruction T π s
  · intro either; obtain ⟨E, _, good⟩ := get either; exact ⟨E, good⟩

/-- **Full complementation on the marked remainder lifts precisely for countable bases.**
A homeomorphism of the whole hyperspace can send every infinity-containing compact set to
its counterpart with all ordinary membership bits reversed if and only if the discrete base
is countable. Infinity itself remains present in each of these marked compact sets.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19′2x, 19.Jx–Kx, printed p. 102, for the base one-point compactification only.
The hyperspace statement here is derived. -/
theorem complement_iff : (∃ E : H ≃ₜ H, ∀ b : B, E (anchor b) = anchor (fun d => !(b d))) ↔
    Countable D := by
  have e (b : B) : flip univ b = fun d => !(b d) := by funext d; simp [flip]
  simpa only [e, finite_univ_iff,
    or_iff_left_of_imp (fun h : Finite D => @Finite.to_countable _ h)] using
    (liftability (D := D) univ).1

end Topology.VietorisLift
