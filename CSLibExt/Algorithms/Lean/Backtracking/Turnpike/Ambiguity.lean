/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Backtracking.Turnpike.Decision

/-!
# Two exact reconstructions not related by reflection

The distances in the example are all distinct: even this is not a sufficient uniqueness
hypothesis. The two sets have the same minimum and maximum, so normalization has already
removed translation. Reflection in that common span still does not identify them.
-/

public section
namespace Cslib.Algorithms.Lean.Turnpike
open Int.Turnpike MetaMathlibExt.Complexity.NPComplete.PartialDigestSuperset

/-- **Distinct solutions in different reflection orbits for one six-point input.**
Both displayed normalized sets have all the distances from one to seventeen except
fourteen and fifteen, each once. Neither equality nor reflection explains the pair.

Source: explicit finite example; membership and non-equivalence verified here. -/
theorem two_orbits_example :
    let P : Finset ℤ := {0,1,4,10,12,17}; let Q : Finset ℤ := {0,1,8,11,13,17}
    let D : Multiset ℕ := ([1,2,3,4,5,6,7,8,9,10,11,12,13,16,17] : List ℕ)
    P ∈ reconstruct 6 D ∧ Q ∈ reconstruct 6 D ∧ P ≠ Q ∧ mirror 17 P ≠ Q := by
  dsimp only; rw [mem_reconstruct,mem_reconstruct]
  refine ⟨⟨⟨fun _ => by decide,by decide⟩,by decide,by decide⟩,
    ⟨⟨fun _ => by decide,by decide⟩,by decide,by decide⟩,by decide,by decide⟩

end Cslib.Algorithms.Lean.Turnpike
