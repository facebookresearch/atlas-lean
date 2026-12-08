/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.KourovkaNotebookSharedDefs

namespace MathlibExt.GroupTheory.KourovkaNotebookShared

/-- The trivial group is conjugacy separable: any two of its elements are equal, so conjugate. -/
example : IsConjugacySeparable Unit := by
  simp [IsConjugacySeparable]

/-- The identity of the regular wreath product lies in the restricted wreath product. -/
example : (1 : Multiplicative (ZMod 2) ≀ᵣ Multiplicative (ZMod 3)) ∈
    restrictedWreath (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) := by
  simp

/-- With no laws, the verbal subgroup is trivial. -/
example : verbalSubgroup ∅ (Multiplicative (ZMod 4)) = ⊥ := by
  simp [verbalSubgroup]

/-- With the single law `x₀`, every element is a value of a word in the law, so the verbal
subgroup is the whole group. -/
example (G : Type) [Group G] : verbalSubgroup {FreeGroup.of 0} G = ⊤ :=
  eq_top_iff.2 fun x _ => Subgroup.subset_normalClosure ⟨FreeGroup.of 0, rfl, fun _ => x, by simp⟩

/-- The word `x₀` evaluates to the first assigned element. -/
example (g : ℕ → Multiplicative (ZMod 5)) : FreeGroup.lift g (FreeGroup.of 0) = g 0 := by
  simp

/-- The empty word evaluates to the identity in any group. -/
example (g : ℕ → Multiplicative (ZMod 5)) : FreeGroup.lift g 1 = 1 := by
  simp

end MathlibExt.GroupTheory.KourovkaNotebookShared
