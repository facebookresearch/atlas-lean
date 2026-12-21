/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ContinuousMap.DiscreteTarget.Contrast
public import Mathlib.Topology.ClopenBox
import Mathlib.Tactic

/-!
# Countable colorings and marked clopen fibers
-/

public noncomputable section
open Set Function Topology TopologicalSpace Filter
namespace ContinuousMap.DiscreteTarget

local notation "Cantor" => (ℕ → Bool)

variable {X D : Type*} [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D]

@[expose]
def fibers (f : C(X, D)) (d : D) : Clopens X :=
  ⟨f ⁻¹' {d},(isClopen_discrete _).preimage f.continuous⟩

lemma fibers_injective : Injective (fibers (X := X) (D := D)) := by
  intro f g e; ext x
  have h := congrArg (fun u : D → Clopens X => x ∈ u (f x)) e
  exact (Eq.mp h (show x ∈ fibers f (f x) from rfl)).symm

/-- **For finitely many colors, countability of the colorings is countability of the clopen sets.**
With a finite discrete target having at least two points, there are at most countably many
continuous maps if and only if the source has at most countably many clopen subsets.

Source: Derived in connection with the counting problem posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §25x, Problem 25.6x, printed p. 135.
-/
theorem countable_iff [Finite D] [Nontrivial D] : Countable C(X, D) ↔ Countable (Clopens X) := by
  constructor
  · intro h
    let e := (clopens_binary X).symm.toEmbedding.trans (inject_binary (D := D))
    exact e.injective.countable
  · intro h; exact (fibers_injective (X := X) (D := D)).countable

/-- **Finite nontrivial colorings of the binary sequence space form a countably infinite set.**
For any fixed finite discrete target with at least two points, the set of continuous maps
from the binary sequence space is countably infinite. This is a statement about the common
underlying set of the pointwise and compact-open mapping spaces.

Source: Derived in connection with the counting problem posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §25x, Problem 25.6x, printed p. 135.
-/
theorem cantor_count (D : Type*) [TopologicalSpace D] [DiscreteTopology D] [Finite D]
    [Nontrivial D] :
    Countable C(Cantor, D) ∧ Infinite C(Cantor, D) := by
  have := infinitely_many_components (A := Cantor)
  exact ⟨countable_iff.mpr (Clopens.countable_iff_secondCountable.mpr inferInstance),infinite_maps⟩

end ContinuousMap.DiscreteTarget
