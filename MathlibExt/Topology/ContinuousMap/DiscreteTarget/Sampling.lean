/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ContinuousMap.DiscreteTarget.Hitting
import Mathlib.Tactic

/-!
# Least size of a finite observation set
-/

public noncomputable section
open Set Function Topology TopologicalSpace Filter
namespace ContinuousMap.DiscreteTarget

variable {X : Type*} [TopologicalSpace X] [Finite (ConnectedComponents X)]

/-- **One observation per component is optimal for finitely many connected components.**
Every finite set that meets every nonempty clopen subset has at least as many elements as
there are connected components. A set of exactly this size suffices.

Source: Derived in connection with the counting problem posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §25x, Problem 25.6x, printed p. 135.
-/
theorem optimal_samples (X : Type*) [TopologicalSpace X] [Finite (ConnectedComponents X)] :
    (∀ F : Set X, F.Finite → Hits F → Nat.card (ConnectedComponents X) ≤ Nat.card F) ∧
    ∃ F : Set X, F.Finite ∧ Hits F ∧ Nat.card F = Nat.card (ConnectedComponents X) := by
  constructor
  · intro F fin hit; have := fin.to_subtype
    exact Nat.card_le_card_of_surjective _ (hits_components.mp hit)
  · let r := surjInv (α := X) ConnectedComponents.surjective_coe
    have sec := rightInverse_surjInv (α := X) ConnectedComponents.surjective_coe
    refine ⟨range r,finite_range r,hits_components.mpr (fun c => ⟨⟨r c,mem_range_self c⟩,sec c⟩),?_⟩
    exact Nat.card_congr (Equiv.ofInjective r sec.injective).symm

end ContinuousMap.DiscreteTarget
