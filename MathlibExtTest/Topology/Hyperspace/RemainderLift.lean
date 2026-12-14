/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Hyperspace.RemainderLift.Liftability
import Mathlib.Tactic

open Set Function Filter Topology TopologicalSpace OnePoint Topology.VietorisLift
open scoped Topology OnePoint symmDiff

namespace VietorisLiftTest
variable {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
local notation "H" => Compacts (OnePoint D)
local notation "B" => D → Bool

example (F : Finset D) (d : D) : (d : OnePoint D) ∈ label F ↔ d ∈ F := label_mem F d

example (b : B) : (∞ : OnePoint D) ∈ anchor b := inf_anchor b

example (F : Finset D) (b : B) : label F ≠ anchor b := disjoint_marks F b

example : (∞ : OnePoint D) ∉ label (∅ : Finset D) := inf_label _

example (F : Finset D) : IsOpen ({label F} : Set H) := label_open F

example [Infinite D] : DenseRange (label (D := D)) := (marks (D := D)).1

example : IsClosedEmbedding (chart (D := D)) := closed_chart.1

example : IsClosedEmbedding (anchor (D := D)) := marked_remainder.1

example (b : B) : readBits (anchor b) = b := read_anchor b

example (F : Finset D) : readBits (label F) = bits F := read_label F

example [Infinite D] (b : B) : ¬ IsOpen ({anchor b} : Set H) :=
  fun h => (isolated_iff _).mp h (inf_anchor b)

example (F : Finset D) (b : B) : tag F (anchor b) ≠ true :=
  fun h => disjoint_marks F b ((tag_true ..).mp h).symm

example (h : B ≃ₜ B) (π : Equiv.Perm (Finset D)) (F : Finset D) :
    act h π (label F) = label (π F) := act_label h π F

example (h : B ≃ₜ B) (π : Equiv.Perm (Finset D)) (b : B) :
    act h π (anchor b) = anchor (h b) := act_anchor h π b

example (h : B ≃ₜ B) (π : Equiv.Perm (Finset D)) (c : Continuous (act h π)) (d : D) :
    (errors h π d).Finite := necessary c d

example (h : B ≃ₜ B) (π : Equiv.Perm (Finset D)) (s : ∀ d, (errors h π d).Finite) :
    ∃! E : H ≃ₜ H, Agrees E h π := (coordinate_test h π).mpr s

example (T : Set D) (fin : T.Finite) : ∃ E : H ≃ₜ H, Involutive E ∧
    ∀ b, E (anchor b) = anchor (flip T b) := (liftability T).2 (.inr fin)

example [Countable D] (T : Set D) : ∃ E : H ≃ₜ H, Involutive E ∧
    ∀ b, E (anchor b) = anchor (flip T b) := (liftability T).2 (.inl inferInstance)

example (T : Set D) (h : ¬ Countable D) (inf : T.Infinite) :
    ¬ ∃ E : H ≃ₜ H, ∀ b, E (anchor b) = anchor (flip T b) :=
  fun e => ((liftability T).1.mp e).elim h inf

example : (∃ E : H ≃ₜ H, ∀ b : B, E (anchor b) = anchor (fun d => !(b d))) ↔ Countable D :=
  complement_iff

end VietorisLiftTest
